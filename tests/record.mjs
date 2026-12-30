// Records a small varied set of real transactions from a public mainnet RPC node, with read-only calls, into
// tests/transactions.json: the raw bytes, and how the node itself reads the instructions ("jsonParsed").
//   node tests/record.mjs [RPC URL]
// Transactions of version 1 are recorded too: the reader has to refuse them.
// The file is in the repository, so the tests do not need this script or the network.
import fs from "node:fs";

const url = process.argv[2] ?? "https://api.mainnet-beta.solana.com";
const out = new URL("./transactions.json", import.meta.url);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

async function call(method, params) {
  for (let i = 0; ; i++) {
    const r = await fetch(url, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    });
    const body = await r.json().catch(() => ({}));
    if (body.result !== undefined) return body.result;
    if (i === 4) throw new Error(`${method}: ${r.status} ${JSON.stringify(body.error)}`);
    await sleep(4000);
  }
}

const seen = new Map(); // feature -> how many recorded transactions have it
const kept = [];
const wanted = [" approve", " setAuthority", " transfer", " transferChecked", " closeAccount", " create", " createIdempotent"];
const tip = await call("getSlot", [{ commitment: "finalized" }]);
for (let n = 0; n < 40 && kept.length < 60 && !(n >= 12 && wanted.every((w) => [...seen.keys()].some((f) => f.endsWith(w)))); n++) {
  const slot = tip - 50 - n * 997;
  const options = { transactionDetails: "full", rewards: false, maxSupportedTransactionVersion: 1, commitment: "finalized" };
  let raw, parsed;
  try {
    raw = await call("getBlock", [slot, { ...options, encoding: "base64" }]);
    await sleep(1500);
    parsed = await call("getBlock", [slot, { ...options, encoding: "jsonParsed" }]);
    await sleep(1500);
  } catch (e) {
    console.log(`slot ${slot}: ${e.message}`);
    continue;
  }
  for (let i = 0; i < raw.transactions.length; i++) {
    const p = parsed.transactions[i];
    const message = p.transaction.message;
    const instructions = message.instructions.map((x) =>
      x.parsed && typeof x.parsed === "object"
        ? { program: x.programId, type: x.parsed.type, info: x.parsed.info }
        : { program: x.programId });
    if (p.version === 1 && seen.get("version 1") >= 3) continue;
    const features = [`version ${p.version}`, `${p.transaction.signatures.length} signatures`,
      `${(message.addressTableLookups ?? []).length} tables`,
      ...instructions.map((x) => `${p.version} ${x.program} ${x.type ?? ""}`)].filter((f) => !/ signatures$/.test(f) || !/^[3-9]/.test(f));
    const known = /^(1111|Compute|Token|AToken|Vote1)/;
    const fresh = features.filter((f) => !(p.version === 1) && !(seen.get(f) >= 1) && (!/ .{32,} /.test(f) || known.test(f.split(" ")[1])));
    if (p.version === 1) fresh.push("version 1");
    const novel = features.filter((f) => !seen.has(f));
    if (fresh.length === 0 && !(novel.length > 0 && kept.length % 3 === 0 && kept.length < 30)) continue;
    for (const f of features) seen.set(f, (seen.get(f) ?? 0) + 1);
    kept.push({ slot, signature: p.transaction.signatures[0], version: p.version, base64: raw.transactions[i].transaction[0], instructions });
  }
  console.log(`slot ${slot}: ${kept.length} kept`);
}
fs.writeFileSync(out, "[\n" + kept.map((t) => JSON.stringify(t)).join(",\n") + "\n]\n");
console.log([...seen].map(([f, n]) => `${n}  ${f}`).filter((s) => / (1111|Compute|Token|AToken|Vote1)|version|tables|signatures/.test(s)).sort().join("\n"));
