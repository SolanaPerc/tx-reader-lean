// Compares this library with @solana/web3.js, on the recorded transactions and on thousands of broken variants of them.
//   node tests/compare.mjs PATH-TO-tx-reader-tests PATH-TO-tx-reader
//
// The rule, for every input:
// * both read it: every field is the same (signatures, header, addresses, blockhash, instructions, look-ups, who signs,
//   what is writable);
// * web3.js reads it and the library refuses it: `whyRefused` below, written on its own, must find a reason, and the
//   library must have named one of the reasons found;
// * web3.js refuses it: the library must refuse it too.
// The lines on the screen are compared with how the RPC node read the same instructions, and with web3.js's own decoder for
// the compute budget.
import fs from "node:fs";
import { spawnSync } from "node:child_process";
import { VersionedTransaction, PublicKey, ComputeBudgetInstruction, TransactionInstruction } from "@solana/web3.js";

const binary = process.argv[2];
const recorded = JSON.parse(fs.readFileSync(new URL("./transactions.json", import.meta.url), "utf8"));
const hex = (b) => Buffer.from(b).toString("hex");
let failures = 0;
const fail = (text) => { if (++failures <= 20) console.log("FAIL " + text); };

function ask(mode, inputs) {
  const r = spawnSync(binary, [mode], { input: inputs.map(hex).join("\n") + "\n", maxBuffer: 1 << 30, encoding: "utf8" });
  const lines = r.stdout.split("\n").slice(0, -1);
  if (r.status !== 0 || lines.length !== inputs.length) throw new Error(`${binary} ${mode}: ${lines.length} answers for ${inputs.length} inputs ${r.stderr}`);
  return lines;
}

// ---- web3.js's reading, as plain objects ----

function readWeb3(bytes) {
  let t;
  try { t = VersionedTransaction.deserialize(Uint8Array.from(bytes)); } catch { return null; }
  const m = t.message;
  if (m.version !== "legacy" && m.version !== 0) return null;
  const lookups = m.version === 0 ? m.addressTableLookups : [];
  const count = m.staticAccountKeys.length + lookups.reduce((n, l) => n + l.writableIndexes.length + l.readonlyIndexes.length, 0);
  return {
    version: m.version === 0 ? "v0" : "legacy",
    signatures: t.signatures.map((s) => [...s]),
    header: [m.header.numRequiredSignatures, m.header.numReadonlySignedAccounts, m.header.numReadonlyUnsignedAccounts],
    keys: m.staticAccountKeys.map((k) => [...k.toBytes()]),
    blockhash: [...new PublicKey(m.recentBlockhash).toBytes()],
    instructions: m.compiledInstructions.map((x) => ({ program: x.programIdIndex, accounts: [...x.accountKeyIndexes], data: [...x.data] })),
    lookups: lookups.map((l) => ({ table: [...l.accountKey.toBytes()], writable: [...l.writableIndexes], readOnly: [...l.readonlyIndexes] })),
    roles: Array.from({ length: count }, (_, i) => (m.isAccountSigner(i) ? "1" : "0") + (m.isAccountWritable(i) ? "1" : "0")),
  };
}

const fields = (t) => [
  t.version, t.signatures.map(hex).join(","), t.header.join(","), t.keys.map(hex).join(","), hex(t.blockhash),
  t.instructions.map((x) => `${x.program}:${hex(x.accounts)}:${hex(x.data)}`).join(","),
  t.lookups.map((l) => `${hex(l.table)}:${hex(l.writable)}:${hex(l.readOnly)}`).join(","), t.roles.join(","),
].join(" ");

// ---- a second writer, and the reasons to be stricter than web3.js ----

// `longer` is the number of the length that is written with one needless byte (for broken variants), or -1.
function write(t, longer = -1) {
  let n = 0;
  const length = (v) => {
    const out = [];
    let rest = v;
    while (rest > 127) { out.push((rest & 127) | 128); rest >>= 7; }
    out.push(rest);
    if (n++ === longer) { out[out.length - 1] |= 128; out.push(0); }
    return out;
  };
  const out = [...length(t.signatures.length), ...t.signatures.flat()];
  if (t.version === "v0") out.push(128);
  out.push(...t.header, ...length(t.keys.length), ...t.keys.flat(), ...t.blockhash, ...length(t.instructions.length));
  for (const x of t.instructions) out.push(x.program, ...length(x.accounts.length), ...x.accounts, ...length(x.data.length), ...x.data);
  if (t.version === "v0") {
    out.push(...length(t.lookups.length));
    for (const l of t.lookups) out.push(...l.table, ...length(l.writable.length), ...l.writable, ...length(l.readOnly.length), ...l.readOnly);
  }
  return { bytes: Buffer.from(out), lengths: n };
}

// What is wrong with the bytes themselves: steps through them by their lengths, whatever form these have.
function walk(bytes) {
  const why = new Set();
  let p = 0;
  const step = (n) => { p += n; if (p > bytes.length) throw "endsEarly"; };
  const byte = () => { step(1); return bytes[p - 1]; };
  const length = () => {
    let v = 0;
    for (let i = 0; ; i++) {
      const x = byte();
      v += (x & 127) * 2 ** (7 * i);
      if (x < 128) {
        if (i > 0 && x === 0) why.add("lengthNotShortest");
        if (v > 65535 || i > 2) why.add("lengthTooLarge");
        return v;
      }
    }
  };
  try {
    if (bytes[0] >= 128) why.add("unknownVersion"); // 128 signatures or more never fit, or a needlessly long count
    step(64 * length());
    const v0 = bytes[p] === 128;
    if (v0) step(1);
    step(3);
    step(32 * length());
    step(32);
    for (let n = length(); n > 0; n--) { step(1); step(length()); step(length()); }
    if (v0) for (let n = length(); n > 0; n--) { step(32); step(length()); step(length()); }
    if (p < bytes.length) why.add("leftOver");
  } catch (e) {
    if (e !== "endsEarly") throw e;
    why.add(e);
  }
  return why;
}

function whyRefused(bytes, t) {
  const why = new Set();
  const [s, rs, ro] = t.header;
  const total = t.keys.length + t.lookups.reduce((n, l) => n + l.writable.length + l.readOnly.length, 0);
  if (bytes.length > 1232) why.add("tooLong");
  for (const w of walk(bytes)) why.add(w);
  if (why.size === 0 && !write(t).bytes.equals(Buffer.from(bytes))) fail(`other bytes, and no reason: ${hex(bytes)}`);
  if (rs >= s) why.add("noPayer");
  if (s + ro > t.keys.length) why.add("headerCounts");
  if (new Set(t.keys.map(hex)).size !== t.keys.length) why.add("duplicateAccount");
  if (t.lookups.some((l) => l.writable.length + l.readOnly.length === 0)) why.add("emptyLookup");
  if (total > 256) why.add("tooManyAccounts");
  if (t.instructions.some((x) => x.program === 0 || x.program >= t.keys.length)) why.add("programIndex");
  if (t.instructions.some((x) => x.accounts.some((i) => i >= total))) why.add("accountIndex");
  if (t.signatures.length !== s) {
    why.add("signatureCount");
    // The message is refused earlier if the signatures it asks for could not fit.
    if (64 * s + bytes.length - 64 * t.signatures.length > 1232) why.add("tooLong");
  }
  return why;
}

const tally = {};
function compare(name, inputs) {
  const answers = ask("--fields", inputs);
  let both = 0, stricter = 0, neither = 0;
  inputs.forEach((bytes, i) => {
    const ours = answers[i], refused = ours.startsWith("refused ") ? ours.slice(8) : null;
    const t = readWeb3(bytes);
    const show = () => `${name} ${i}: ${hex(bytes)}\n  library: ${ours.slice(0, 200)}`;
    if (t === null) {
      neither++;
      if (!refused) fail(`web3.js refuses, the library reads: ${show()}`);
      return;
    }
    const why = whyRefused(bytes, t);
    if (refused) {
      stricter++;
      tally[refused] = (tally[refused] ?? 0) + 1;
      if (!why.has(refused)) fail(`refused without a reason (${[...why]}): ${show()}`);
    } else {
      both++;
      if (why.size) fail(`read in spite of ${[...why]}: ${show()}`);
      if (ours !== fields(t)) fail(`different fields: ${show()}\n  web3.js: ${fields(t).slice(0, 200)}`);
    }
  });
  console.log(`${name}: ${inputs.length} inputs; ${both} read by both with the same fields, ${neither} refused by both, ${stricter} refused only by the library, each with its reason`);
  return { both, stricter, neither };
}

// ---- 1. the recorded transactions ----

const readable = recorded.filter((t) => t.version !== 1).map((t) => ({ ...t, bytes: Buffer.from(t.base64, "base64") }));
const version1 = recorded.filter((t) => t.version === 1).map((t) => Buffer.from(t.base64, "base64"));
const first = compare("recorded transactions (legacy and version 0)", readable.map((t) => t.bytes));
if (first.both !== readable.length) fail("a recorded transaction was refused");
for (const t of readable)
  if (!Buffer.from(VersionedTransaction.deserialize(t.bytes).serialize()).equals(t.bytes)) fail(`web3.js writes ${t.signature} differently`);
ask("--fields", version1).forEach((a) => { if (a !== "refused unknownVersion") fail(`version 1: ${a}`); });
console.log(`recorded transactions of version 1: ${version1.length}, all refused as an unknown version`);

// ---- 2. the lines ----

const decimal = (amount, decimals) => {
  const s = String(amount).padStart(decimals + 1, "0");
  const whole = s.slice(0, s.length - decimals), part = s.slice(s.length - decimals).replace(/0+$/, "");
  return decimals > 0 && part ? `${whole}.${part}` : whole;
};
const names = { TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA: "SPL Token", TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb: "Token-2022" };
const SYSTEM = "11111111111111111111111111111111", BUDGET = "ComputeBudget111111111111111111111111111111", ASSOCIATED = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
const rights = { mintTokens: "the right to mint", freezeAccount: "the right to freeze", accountOwner: "the ownership", closeAccount: "the right to close" };

// The line the screen should show, from the node's reading `r` and the number of accounts; null for "not understood".
function expected(r, accounts, data) {
  const i = r.info, by = (who) => `, by authority of ${who} (${names[r.program]})`;
  if (r.program === BUDGET) {
    // The network ignores needless bytes at the end; the library does not call that understood.
    if (accounts.length) return null;
    const x = new TransactionInstruction({ programId: new PublicKey(BUDGET), keys: [], data: Buffer.from(data) });
    let type;
    try { type = ComputeBudgetInstruction.decodeInstructionType(x); } catch { type = null; }
    if (type === "SetComputeUnitLimit" && data.length === 5) return `Set the limit of compute units to ${ComputeBudgetInstruction.decodeSetComputeUnitLimit(x).units}`;
    if (type === "SetComputeUnitPrice" && data.length === 9) return `Set the priority fee to ${ComputeBudgetInstruction.decodeSetComputeUnitPrice(x).microLamports} millionths of a lamport per compute unit`;
    if (type === "RequestHeapFrame" && data.length === 5) return `Ask for ${ComputeBudgetInstruction.decodeRequestHeapFrame(x).bytes} bytes of working memory`;
    if (data[0] === 4 && data.length === 5) return `Set the limit of loaded account data to ${Buffer.from(data).readUInt32LE(1)} bytes`;
    return null;
  }
  if (r.program === SYSTEM && r.type === "transfer" && accounts.length === 2)
    return `Send ${decimal(i.lamports, 9)} SOL (${i.lamports} lamports) from ${i.source} to ${i.destination}`;
  if (r.program === ASSOCIATED && accounts.length === 6 && (r.type === "create" || r.type === "createIdempotent"))
    return `Create token account ${i.account} of ${i.wallet} for token ${i.mint}${r.type === "create" ? "" : " if it does not exist"}, paid by ${i.source} (${names[i.tokenProgram]})`;
  if (!names[r.program]) return null;
  const token2022 = names[r.program] === "Token-2022";
  if (r.type === "transfer" && accounts.length === 3)
    return `Send ${i.amount} units of a token that the message does not name from token account ${i.source} to token account ${i.destination}${by(i.authority)}`;
  if (r.type === "transferChecked" && accounts.length === 4)
    return `Send ${decimal(i.tokenAmount.amount, i.tokenAmount.decimals)} of token ${i.mint} (${i.tokenAmount.amount} units, ${i.tokenAmount.decimals} decimals) from token account ${i.source} to token account ${i.destination}, by authority of ${i.authority} (${names[r.program]}${token2022 ? "; the token may take a fee from this" : ""})`;
  if (r.type === "approve" && accounts.length === 3)
    return `Allow ${i.delegate} to take up to ${i.amount} units from token account ${i.source}${by(i.owner)}`;
  if (r.type === "closeAccount" && accounts.length === 3)
    return `Close token account${token2022 ? " or mint" : ""} ${i.account ?? i.mint} and send its SOL to ${i.destination}${by(i.owner)}`;
  if (r.type === "setAuthority" && accounts.length === 2 && rights[i.authorityType])
    return i.newAuthority ? `Give ${rights[i.authorityType]} of ${i.account ?? i.mint} to ${i.newAuthority}${by(i.authority)}`
      : i.authorityType === "closeAccount" ? `Cancel the separate right to close token account ${i.account}, so that its owner has it again${by(i.authority)}`
      : `Give up ${rights[i.authorityType]} of ${i.account ?? i.mint} for ever${by(i.authority)}`;
  return null;
}

const kinds = {};
let understood = 0, open = 0;
// The whole text has to be the same, line by line: also who signs, what may be changed, and the entries of tables.
function compareText(bytes, instructions, text, name) {
  const t = readWeb3(bytes), key = (k) => new PublicKey(Uint8Array.from(k)).toBase58();
  const entries = (side) => t.lookups.flatMap((l) => l[side].map((e) => `entry ${e} of table ${key(l.table)} (its address is not in the message)`));
  const places = [...t.keys.map(key), ...entries("writable"), ...entries("readOnly")];
  const account = (i) => {
    const roles = [t.roles[i][0] === "1" ? "signs" : "", t.roles[i][1] === "1" ? "may be changed" : ""].filter((r) => r);
    return places[i] + (roles.length ? ` (${roles.join(", ")})` : "");
  };
  const lines = [];
  let all = true;
  instructions.forEach((r, i) => {
    const { accounts, data } = t.instructions[i];
    const fromTable = accounts.some((a) => a >= t.keys.length);
    const want = fromTable ? null : expected(r, accounts, data);
    if (want !== null) {
      understood++;
      const kind = want.split(" ").slice(0, 3).join(" ").replace(/ [\d.]+ ?.*/, "").replace(/ \w{32,}.*/, "") + (names[r.program] ? ` (${names[r.program]})` : "");
      kinds[kind] = (kinds[kind] ?? 0) + 1;
      lines.push(`${i + 1}. ${want}`);
    } else {
      open++; all = false;
      const known = [SYSTEM, BUDGET, ASSOCIATED, ...Object.keys(names)].includes(r.program);
      const why = !known ? "unknown program" : fromTable ? "an account comes from a look-up table" : "unknown instruction of a known program";
      lines.push(`${i + 1}. NOT UNDERSTOOD (${why}): program ${r.program}, accounts: ${accounts.length}, bytes of data: ${data.length}`,
        ...accounts.map((a) => "     account " + account(a)), `     data ${data.length ? hex(data) : "(none)"}`);
    }
  });
  lines.unshift(all ? "Every instruction was understood" : "WARNING: this transaction does something that is NOT UNDERSTOOD here",
    `Instructions: ${instructions.length}`, ...t.keys.slice(0, t.header[0]).map((_, i) => "Signer: " + account(i)), `Fee paid by: ${key(t.keys[0])}`);
  const got = text.split("\t"), at = lines.findIndex((l, i) => l !== got[i]);
  if (at >= 0) fail(`${name}, line ${at}: want "${lines[at]}", got "${got[at]}"`);
  else if (got.length !== lines.length) fail(`${name}: ${got.length} lines instead of ${lines.length}`);
}
const texts = ask("--text", readable.map((t) => t.bytes));
readable.forEach((t, i) => compareText(t.bytes, t.instructions, texts[i], t.signature));
console.log(`lines: ${understood} understood and the same as the node's reading, ${open} not understood and shown in full`);
console.log("  understood: " + Object.entries(kinds).map(([k, n]) => `${k} ${n}`).join("; "));

// The command line tool: base64 as an argument, hex on standard input, and only the message.
const tool = process.argv[3];
readable.forEach((t, i) => {
  const run = (args, input) => spawnSync(tool, args, { input, encoding: "utf8" });
  const { version } = readWeb3(t.bytes), message = t.bytes.subarray(1 + 64 * t.bytes[0]), kind = version === "v0" ? "version 0" : version;
  const lines = texts[i].split("\t").join("\n") + "\n", status = lines.startsWith("WARNING") ? 3 : 0;
  for (const [r, head] of [
    [run([t.base64]), `Transaction, ${kind}, ${t.bytes.length} bytes`],
    [run([], hex(t.bytes) + "\n"), `Transaction, ${kind}, ${t.bytes.length} bytes`],
    [run(["--message", "--base64", message.toString("base64")]), `Message, ${kind}, ${message.length} bytes`],
  ]) if (r.stdout !== `${head}\n${lines}` || r.status !== status) fail(`command line tool, ${t.signature}: ${r.status} ${r.stdout.slice(0, 200)}`);
});
const huge = spawnSync(tool, [], { input: "0".repeat(40000000), encoding: "utf8" });
if (huge.status !== 1 || !huge.stdout.startsWith("REFUSED: longer")) fail(`command line tool: 40 million digits: ${huge.status} ${huge.signal}`);
if (spawnSync(tool, ["zz!"]).status !== 2 || spawnSync(tool, ["00"]).status !== 1) fail("command line tool: status of bad input");
console.log("command line tool: the same lines from hex, from base64 and from the message alone");

// ---- 3. broken variants ----

let state = 20261230;
const random = (n) => { state ^= state << 13; state ^= state >>> 17; state ^= state << 5; return (state >>> 0) % n; };
const copy = (x) => JSON.parse(JSON.stringify(x));
const pick = (l) => l[random(l.length)];

function broken(bytes, t) {
  const b = [...bytes], at = random(b.length), u = copy(t);
  switch (random(16)) {
    case 0: return b.slice(0, at);
    case 1: b[at] ^= 1 << random(8); return b;
    case 2: b[at] = random(256); return b;
    case 3: b.splice(at, 1); return b;
    case 4: b.splice(at, 0, random(256)); return b;
    case 5: return [...b, ...Array.from({ length: 1 + random(3) }, () => random(256))];
    case 6: { const { lengths } = write(t); return [...write(t, random(lengths)).bytes]; }
    case 7: u.header[random(3)] = random(random(2) ? 256 : u.keys.length + 2); break;
    case 8: if (u.instructions.length) pick(u.instructions).program = random(u.keys.length + 4); break;
    case 9: { const x = u.instructions.filter((y) => y.accounts.length); if (x.length) { const y = pick(x); y.accounts[random(y.accounts.length)] = random(u.keys.length + 40); } break; }
    case 10: u.keys[random(u.keys.length)] = copy(pick(u.keys)); break;
    case 11: if (random(2)) u.signatures.push(copy(u.signatures[0])); else u.signatures.pop(); break;
    case 12: u.version = u.version === "v0" ? "legacy" : "v0"; if (u.version === "legacy") u.lookups = []; break;
    case 13: u.version = "v0"; u.lookups.push({ table: copy(u.blockhash), writable: Array.from({ length: random(3) }, () => random(256)), readOnly: Array.from({ length: random(3) }, () => random(256)) }); break;
    case 14: u.instructions.splice(random(u.instructions.length + 1), random(2), { program: 1 + random(u.keys.length), accounts: [], data: Array.from({ length: random(200) }, () => random(256)) }); break;
    case 15: u.version = "v0"; u.lookups.push({ table: copy(u.blockhash), writable: Array.from({ length: 200 + random(60) }, (_, i) => i), readOnly: [] }); break;
  }
  return [...write(u).bytes];
}
const variants = [];
for (const t of readable) {
  const fieldsOf = readWeb3(t.bytes);
  for (let i = 0; i < 400; i++) variants.push(Buffer.from(broken(t.bytes, fieldsOf)));
}
const result = compare("broken variants", variants);
console.log("  refused only by the library: " + Object.entries(tally).map(([k, n]) => `${k} ${n}`).join("; "));
if (!result.both || !result.stricter || !result.neither) fail("the variants do not cover all three cases");

// ---- 4. every action once, made by hand from the documented layouts ----

const keyAt = (n) => Array.from({ length: 32 }, (_, i) => (n * 37 + i * 11 + 5) % 256);
const le = (v, n) => Array.from({ length: n }, (_, i) => Number((BigInt(v) >> BigInt(8 * i)) & 255n));
const made = [];
const bs = (n) => new PublicKey(Uint8Array.from(keyAt(n))).toBase58();
const make = (program, accounts, data, reading) => {
  const programs = accounts.filter((a) => typeof a === "string");
  const keys = [0, 1, 2, 3, 4].map(keyAt).concat([...new Set([program, ...programs])].map((p) => [...new PublicKey(p).toBytes()]));
  const index = (a) => (typeof a === "string" ? keys.findIndex((k) => hex(k) === hex(new PublicKey(a).toBytes())) : a);
  const t = { version: "legacy", signatures: [Array(64).fill(7)], header: [1, 0, 1], keys, blockhash: keyAt(99),
    instructions: [{ program: index(program), accounts: accounts.map(index), data }], lookups: [] };
  made.push({ bytes: write(t).bytes, instructions: [{ program, ...reading }] });
};
const big = "18446744073709551615";
make(SYSTEM, [0, 1], [2, 0, 0, 0, ...le(big, 8)], { type: "transfer", info: { source: bs(0), destination: bs(1), lamports: big } });
for (const p of Object.keys(names)) {
  make(p, [1, 2, 0], [3, ...le(1234567, 8)], { type: "transfer", info: { source: bs(1), destination: bs(2), authority: bs(0), amount: "1234567" } });
  for (const [amount, decimals] of [["1500000", 6], ["1", 9], [big, 0], ["100", 2], ["0", 6], ["5", 255]])
    make(p, [1, 3, 2, 0], [12, ...le(amount, 8), decimals], { type: "transferChecked", info: { source: bs(1), mint: bs(3), destination: bs(2), authority: bs(0), tokenAmount: { amount, decimals } } });
  make(p, [1, 2, 0], [4, ...le(big, 8)], { type: "approve", info: { source: bs(1), delegate: bs(2), owner: bs(0), amount: big } });
  make(p, [1, 2, 0], [9], { type: "closeAccount", info: { account: bs(1), destination: bs(2), owner: bs(0) } });
  Object.keys(rights).forEach((authorityType, code) => {
    make(p, [1, 0], [6, code, 1, ...keyAt(4)], { type: "setAuthority", info: { account: bs(1), authority: bs(0), authorityType, newAuthority: bs(4) } });
    make(p, [1, 0], [6, code, 0], { type: "setAuthority", info: { account: bs(1), authority: bs(0), authorityType, newAuthority: null } });
  });
  for (const [data, type] of [[[], "create"], [[0], "create"], [[1], "createIdempotent"]])
    make(ASSOCIATED, [0, 1, 2, 3, SYSTEM, p], data, { type, info: { source: bs(0), account: bs(1), wallet: bs(2), mint: bs(3), tokenProgram: p } });
  // One byte or one account more, or a wrong tag: not understood.
  for (const [accounts, data] of [[[1, 2, 0], [3, ...le(5, 8), 0]], [[1, 2, 0, 4], [3, ...le(5, 8)]], [[1, 2, 0], [3, ...le(5, 7)]], [[1, 0], [6, 4, 0]], [[1, 0], [6, 0, 2]],
    [[1, 0], [6, 0, 1, ...keyAt(4).slice(1)]], [[1, 2, 0], []], [[1, 2, 0], [5]]]) make(p, accounts, data, {});
}
for (const data of [[1, ...le(65536, 4)], [2, ...le(200000, 4)], [3, ...le(big, 8)], [4, ...le(1000000, 4)], [5, 0, 0, 0, 0], [2, 1, 2, 3], []]) make(BUDGET, [], data, {});
// Two signers, one of them read-only, and accounts from two tables: every role once.
made.push({ bytes: write({ version: "v0", signatures: [Array(64).fill(7), Array(64).fill(8)], header: [2, 1, 1], keys: [0, 1, 2, 3].map(keyAt), blockhash: keyAt(99),
  instructions: [{ program: 3, accounts: [0, 1, 2, 3, 4, 5, 6, 7], data: [1, 254] }],
  lookups: [{ table: keyAt(20), writable: [9], readOnly: [0, 255] }, { table: keyAt(21), writable: [7], readOnly: [] }] }).bytes, instructions: [{ program: bs(3) }] });
compare("instructions made by hand", made.map((m) => m.bytes));
ask("--text", made.map((m) => m.bytes)).forEach((text, i) => compareText(made[i].bytes, made[i].instructions, text, `made by hand ${i}`));

console.log(failures ? `${failures} FAILURES` : "no differences left unexplained");
process.exit(failures ? 1 : 0);
