// Compares web/dist/reader.wasm with the native command line tool, whole text and exit status, in Node:
//   node web/check.mjs
// Run scripts/check.sh and web/build.sh first. The inputs are all those of tests/compare.mjs (recorded transactions, broken variants,
// transactions made by hand), each in hex, in base64 and as a message alone, and a few thousand more: random numbers, white
// space, text that is neither, the largest and slowest. Then it breaks the engine on purpose and wants to see differences.
import fs from "node:fs";
import crypto from "node:crypto";
import { spawn, spawnSync } from "node:child_process";
import { loadReader, newEngine, wasmHash } from "./dist/reader.mjs";
import { differences, differencesInParallel } from "./compare.mjs";

process.chdir(new URL("..", import.meta.url).pathname);
const tool = ".lake/build/bin/tx-reader", out = "build/web-check";
const wasm = fs.readFileSync("web/dist/reader.wasm"), module = new WebAssembly.Module(wasm);
let failures = 0;
const fail = (text) => { if (++failures <= 20) console.log("FAIL " + text); };
const t0 = performance.now(), seconds = () => ((performance.now() - t0) / 1000).toFixed(1) + " s";
if (wasmHash !== "sha256-" + crypto.createHash("sha256").update(wasm).digest("base64")) fail("reader.mjs names another reader.wasm");

// ---- the inputs ----

fs.mkdirSync(out, { recursive: true });
if (!fs.existsSync("build/check/inputs")) throw new Error("run scripts/check.sh first: it writes the inputs of tests/compare.mjs to build/check/inputs");
const inputs = fs.readFileSync("build/check/inputs", "utf8").split("\n").slice(0, -1).map((h) => Buffer.from(h, "hex"));
console.log(`${inputs.length} inputs from tests/compare.mjs`);
if (inputs.length < 37000) fail("some inputs are missing");

let state = 20261231;
const random = (n) => { state ^= state << 13; state ^= state >>> 17; state ^= state << 5; return (state >>> 0) % n; };
const some = (n, f = () => random(256)) => Array.from({ length: n }, f);
const TOKEN = Buffer.from("06ddf6e1ee758fde18425dbce46ccddab61afc4d83b90d27febdf928d8a18bfc", "hex"); // Token-2022
// Numbers of all sizes, for the arithmetic without GMP: a transfer with a random amount, 0 to 255 decimals and special addresses.
const special = [() => some(32), () => [...some(random(32), () => 0), ...some(32)].slice(0, 32), () => some(32, () => 255), () => [128, ...some(31, () => 0)],
  () => some(32, () => (random(2) ? 0 : 255)), () => [...some(28, () => 0), ...some(4)], () => [...some(24, () => 0), 0, 0, 0, 1, 0, 0, 0, 0]];
const numbers = some(3000, (_, i) => {
  const keys = some(4, () => special[random(special.length)]());
  const amount = Buffer.from(random(3) ? some(8) : [...some(1 + random(7)), ...some(8, () => 0)].slice(0, 8));
  return Buffer.from([1, ...some(64), 1, 0, 1, 5, ...keys.flat(), ...TOKEN, ...some(32), 1, 4, 4, 1, 3, 2, 0, 10, 12, ...amount, i % 256]);
});
// The slowest: 4096 bytes of version 1 whose instructions name as many accounts as fit.
const heavy = (n) => {
  const keys = some(2, () => some(32)).flat(), heads = [], tails = [];
  let room = 4096 - 42 - 64 - 64;
  for (let left = n; left > 0; left -= 255) { const k = Math.min(255, left); heads.push(1, k, 0, 0); tails.push(...some(k, () => random(2))); }
  const b = Buffer.from([129, 1, 0, 1, 0, 0, 0, 0, ...some(32), heads.length / 4, 2, ...keys, ...heads, ...tails, ...some(64)]);
  if (b.length > 4096 || room < 0) throw new Error("too long");
  return b;
};
let most = 3000; while (4 * Math.ceil((most + 1) / 255) + most + 1 + 42 + 128 <= 4096) most++;
const slowest = heavy(most);
fs.writeFileSync(`${out}/slowest`, slowest.toString("hex")); // for web/browser.mjs
const messageOf = (b) => b[0] === 129 ? b.subarray(0, Math.max(0, b.length - 64 * (b[1] ?? 0))) : b.subarray(Math.min(b.length, 1 + 64 * (b[0] ?? 0)));

const asks = []; // [text, messageOnly]
for (const b of [...inputs, ...numbers, slowest, heavy(1), heavy(256)]) asks.push([b.toString("hex"), false], [b.toString("base64"), false], [messageOf(b).toString("hex"), true]);
// Bytes that are a transaction, asked for as a message alone. The last 40 inputs are both.
inputs.forEach((b, i) => { if (i % 25 === 0 || i >= inputs.length - 40) asks.push([b.toString("hex"), true]); });
const first = inputs[0].toString("base64"), firstHex = inputs[0].toString("hex");
const spaced = (t, s) => t.replace(/.{1,7}/g, (x) => x + s[random(s.length)]);
for (const t of [first, firstHex, slowest.toString("base64")]) for (const s of [[" "], ["\t", "  "], [" ", ""], ["\u00a0"], ["\u200b"], ["\u000b"], ["\u000c"], ["\u2003"]]) asks.push([spaced(t, s), false]);
for (const t of ["", " ", "  \t ", "0", "00", "zz!", "=", "====", "AA==", "AB==", "AAA=", "AAB=", "A", "AAAAA", "abc", "abcd", "ABCDEF", "gg", "0x00", "\u00e9", "\u{1f600}", "0\u{1f600}", "-", "-A", "+/+/", "_-_-",
  firstHex.toUpperCase(), "0x" + firstHex, firstHex.slice(1), first.slice(1), first.replace(/=*$/, ""), first + "=", "{\"a\":1}", "00".repeat(4096), "00".repeat(4096) + "0", "00".repeat(4097), "A".repeat(8192), "A".repeat(8193), "81".repeat(4096), "!".repeat(8193), " ".repeat(20000), " ".repeat(20000) + firstHex])
  asks.push([t, false], [t, true]);
for (let i = 0; i < 2000; i++) { const t = [...(random(2) ? first : firstHex)]; t[random(t.length)] = String.fromCharCode(32 + random(95)); asks.push([t.join("").replace(/^-+/, ""), !random(4)]); }
if (asks.some(([t]) => /[\n\0]/.test(t))) throw new Error("an input with a line end");

// ---- the native answers ----

// All of them from tx-reader-tests, which prints for each what the tool prints (both print `Answer.printed`).
const wanted = await native(asks, ".lake/build/bin/tx-reader-tests", ["--tool"], ([t, m]) => `${m ? "m" : "t"}${t}\n`);
console.log(`${asks.length} native answers (${seconds()})`);
async function native(list, command, args, line) {
  const answers = [];
  const shards = 12, size = Math.ceil(list.length / shards);
  await Promise.all(Array.from({ length: shards }, async (_, i) => {
    const part = list.slice(i * size, (i + 1) * size);
    const child = spawn(command, args);
    child.stdin.end(part.map(line).join(""));
    const chunks = [];
    for await (const c of child.stdout) chunks.push(c);
    apart(Buffer.concat(chunks).toString("utf8"), part.length).forEach((a, j) => { answers[i * size + j] = a; });
  }));
  return answers;
}
function apart(text, n) {
  const said = text.split(/^status (\d+)\n/m);
  if (said.length !== 2 * n + 1) throw new Error(`${(said.length - 1) / 2} native answers for ${n} inputs`);
  return Array.from({ length: n }, (_, j) => `${said[2 * j]}status ${said[2 * j + 1]}`);
}

// The tool itself, one run each, for the recorded transactions, those made by hand, the odd texts and some of the broken variants.
const usage = spawnSync(tool, ["--help"], { encoding: "utf8" }).stderr;
const single = asks.map((_, i) => i).filter((i) => i < 3 * 108 || i >= 3 * (inputs.length - 160) && i < 3 * inputs.length || i % 61 === 0);
const loop = `while IFS= read -r mode && IFS= read -r text; do if [ "$mode" = m ]; then ${tool} --message "$text"; else ${tool} "$text"; fi 2>&1; echo "status $?"; done`;
(await native(single.map((i) => asks[i]), "bash", ["-c", loop], ([t, m]) => `${m ? "m" : "t"}\n${t}\n`)).forEach((a, j) => {
  const i = single[j];
  if (a.replace(usage, "usage\n") !== wanted[i]) fail(`the tool and tx-reader-tests differ: ${asks[i][0].slice(0, 3000)}\n  ${a}\n  ${wanted[i]}`);
});
console.log(`${single.length} of them from ${tool} as well, one run each, the same (${seconds()})`);

// ---- the comparison ----

const reader = await loadReader(module);
const different = await differencesInParallel(module, asks, wanted, 12);
different.forEach(fail);
const count = {};
for (const w of wanted) { const k = w.match(/^REFUSED/) ? "refused" : { 0: "understood", 3: "not all understood", 2: "no transaction text" }[w.slice(-1)]; count[k] = (count[k] ?? 0) + 1; }
console.log(`${asks.length} answers compared, ${different.length} different; ${Object.entries(count).map(([k, n]) => `${n} ${k}`).join(", ")} (${seconds()})`);
const double = wanted.filter((w) => w.startsWith("REFUSED: these bytes can be read in two ways")).length;
console.log(`${double} refused because they can be read in two ways: the 40 that were made so, in hex and in base64`);
if (double !== 80) fail("not exactly those 40 can be read in two ways");
for (const k of ["refused", "understood", "not all understood", "no transaction text"]) if (!count[k]) fail(`no input was ${k}`);

// ---- memory and time ----

const engine = newEngine(module), size = () => engine.memory.buffer.byteLength;
const once = (text) => {
  const b = Buffer.from(text), room = engine.reader_room(b.length) >>> 0;
  new Uint8Array(engine.memory.buffer).set(b, room);
  engine.reader_free(engine.reader_read(room, b.length, 0));
};
const start = size(), slow = slowest.toString("hex");
for (let i = 0; i < 20; i++) once(slow);
const before = size();
for (let i = 0; i < 300; i++) { once(slow); once(firstHex); once("zz!"); once(asks[(i * 97) % asks.length][0]); }
console.log(`memory: ${start / 1024} KiB at the start, ${before / 1024} after the slowest input 20 times, ${size() / 1024} after 1200 more inputs`);
if (size() !== before) fail("the memory grows");
const usual = JSON.parse(fs.readFileSync("tests/transactions.json", "utf8")).map((t) => t.base64);
for (let i = 0; i < 3; i++) usual.forEach((t) => reader.read(t));
const t1 = performance.now();
usual.forEach((t) => reader.read(t));
console.log(`a recorded transaction: ${((performance.now() - t1) / usual.length).toFixed(2)} ms on average`);
const times = Array.from({ length: 21 }, () => { const t = performance.now(); reader.read(slow); return performance.now() - t; }).sort((a, b) => a - b);
console.log(`the slowest input (4096 bytes, ${most} accounts named): ${times[10].toFixed(0)} ms in the middle, ${times[20].toFixed(0)} at most`);
{
  const t = performance.now(), r = reader.read("0".repeat(40_000_000));
  if (r.kind !== "refused" || !r.message.startsWith("longer")) fail("40 million digits");
  console.log(`40 million digits: refused after ${(performance.now() - t).toFixed(0)} ms`);
}

// ---- when it stops ----

const good = JSON.stringify(reader.read(first));
// The stack of JavaScript is the stack of WebAssembly as well: with too little left the engine stops in the middle.
let stopped = 0, answered = 0;
const down = (n) => {
  try { down(n + 1); } catch {}
  if (n % 40 !== 0) return;
  try { if (JSON.stringify(reader.read(first)) !== good) fail("another answer with little stack"); else answered++; } catch { stopped++; }
};
down(0);
if (!stopped || !answered) fail(`stack: ${stopped} errors, ${answered} answers`);
if (JSON.stringify(reader.read(first)) !== good) fail("not the same after an error");
console.log(`out of stack: ${stopped} errors and ${answered} right answers on the way back, none wrong, and it reads again afterwards`);
let panicked = false;
try { newEngine(module).reader_panic(); } catch (e) { panicked = true; console.log(`a Lean panic ends the engine: ${e.message}`); }
if (!panicked) fail("a Lean panic goes on");

// ---- can this check fail? ----

const few = Array.from({ length: 1000 }, (_, i) => (i * 7919) % asks.length), fewAsks = few.map((i) => asks[i]), fewWanted = few.map((i) => wanted[i]);
for (const [what, from, to] of [["one letter of a line", "Signer: ", "Signen: "], ["one digit of base 58", "123456789ABCDEFGHJKLMNPQRSTUVWXYZ", "123456789ABCDEFGHJKLMNPQRSTUVWXZY"], ["one reason", "an address is listed twice", "an address is listed trice"]]) {
  const broken = Buffer.from(wasm), at = broken.indexOf(from);
  if (at < 0) { fail(`"${from}" is not in the engine`); continue; }
  broken.write(to, at, "latin1");
  const n = differences(await loadReader(new WebAssembly.Module(broken)), fewAsks, fewWanted).length;
  console.log(`with ${what} changed in the engine: ${n} of ${few.length} answers different`);
  if (!n) fail("this check does not see a broken engine");
}
if (differences(reader, fewAsks, [...fewWanted.slice(1), fewWanted[0]]).length < few.length / 2) fail("this check does not see exchanged answers");

console.log(failures ? `${failures} FAILURES` : `the engine and the tool say the same (${seconds()})`);
process.exit(failures ? 1 : 0);
