// Opens web/dist in a real Chromium under the content policy  script-src 'self' 'wasm-unsafe-eval'  (so without 'unsafe-eval'):
//   node web/browser.mjs PATH-TO-playwright [PORT]
// Compares the recorded transactions with the native tool, and measures. Run web/check.mjs first.
import fs from "node:fs";
import http from "node:http";
import { spawnSync } from "node:child_process";
import { createRequire } from "node:module";

const { chromium } = createRequire(import.meta.url)(process.argv[2]);
const port = Number(process.argv[3] ?? 32411), dist = new URL("./dist/", import.meta.url);
const tool = new URL("../.lake/build/bin/tx-reader", import.meta.url).pathname;
const texts = JSON.parse(fs.readFileSync(new URL("../tests/transactions.json", import.meta.url), "utf8")).map((t) => t.base64);
const want = texts.map((t) => spawnSync(tool, [t], { encoding: "utf8" }).stdout);
const slow = fs.readFileSync(new URL("../build/web-check/slowest", import.meta.url), "utf8");

// The page's own script, so that the policy holds for it.
async function test() {
  const result = {};
  try { result.eval = (0, eval)("1") === 1; } catch { result.eval = false; }
  try {
    const { texts, slow } = await (await fetch("/input.json")).json();
    const t0 = performance.now();
    const { loadReader } = await import("/reader.mjs");
    const reader = await loadReader();
    result.loaded = performance.now() - t0;
    const read = (t) => { const t1 = performance.now(), answer = reader.read(t); return [answer, performance.now() - t1]; };
    result.first = read(texts[0])[1];
    const all = texts.map(read);
    result.answers = all.map((a) => a[0]);
    result.usual = all.reduce((n, a) => n + a[1], 0) / all.length;
    const times = Array.from({ length: 11 }, () => read(slow)[1]);
    result.slow = [times[0], times.sort((a, b) => a - b)[5]];
    result.bad = ["zz!", "", "00"].map((t) => reader.read(t).kind).join();
    const message = Uint8Array.from(atob(texts[1]), (c) => c.charCodeAt(0));
    // The second one is of version 0: its signatures come first.
    result.message = reader.read(btoa(String.fromCharCode(...message.slice(1 + 64 * message[0]))), { messageOnly: true });
  } catch (e) { result.error = String(e); }
  window.result = result;
}
const policy = "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'";
let head = policy, flip = false;
const server = http.createServer((req, res) => {
  const name = req.url.slice(1).split("?")[0];
  const send = (type, body) => res.writeHead(200, { "content-type": type, "content-security-policy": head, "cache-control": "no-store" }).end(body);
  if (name === "") send("text/html", "<!doctype html><title>reader</title><script type=module src=test.mjs></script>");
  else if (name === "test.mjs") send("text/javascript", `${test}\ntest();`);
  else if (name === "input.json") send("application/json", JSON.stringify({ texts, slow }));
  else if (name === "reader.mjs") send("text/javascript", fs.readFileSync(new URL(name, dist)));
  else if (name === "reader.wasm") { const b = fs.readFileSync(new URL(name, dist)); if (flip) b[b.length - 1] ^= 1; send("application/wasm", b); }
  else res.writeHead(404).end();
}).listen(port, "127.0.0.1");
const browser = await chromium.launch();
let failures = 0;
const fail = (t) => { failures++; console.log("FAIL " + t); };
async function open() {
  const page = await browser.newPage();
  await page.goto(`http://127.0.0.1:${port}/`);
  const result = await (await page.waitForFunction(() => window.result)).jsonValue();
  await page.close();
  return result;
}
try {
  const r = await open();
  if (r.error) fail(r.error);
  else {
    if (r.eval) fail("the policy allows eval");
    r.answers.forEach((a, i) => { if (!a.ok || [a.title, ...a.lines, ""].join("\n") !== want[i]) fail(`transaction ${i}`); });
    if (r.bad !== "not-text,empty,refused") fail(r.bad);
    if (!r.message.ok || !r.message.title.startsWith("Message, ") || r.message.lines.join() !== r.answers[1].lines.join()) fail("the message alone");
    console.log(`Chromium ${browser.version()}, ${policy}: ${texts.length} recorded transactions as the tool reads them`);
    console.log(`loaded in ${r.loaded.toFixed(0)} ms, first answer ${r.first.toFixed(1)} ms, then ${r.usual.toFixed(2)} ms for one; the slowest input ${r.slow[0].toFixed(0)} ms, then ${r.slow[1].toFixed(0)} ms`);
  }
  // Without WebAssembly, or with another file, there is an error and no answer.
  head = "default-src 'self'; script-src 'self'";
  const without = await open();
  if (!without.error || without.answers) fail("it reads although the policy forbids WebAssembly");
  console.log(`without 'wasm-unsafe-eval': ${without.error}`);
  head = policy; flip = true;
  const other = await open();
  if (!other.error || other.answers) fail("another reader.wasm was loaded");
  console.log(`with one bit of reader.wasm changed: ${other.error}`);
} finally { await browser.close(); server.close(); }
console.log(failures ? `${failures} FAILURES` : "the browser says the same as the tool");
process.exit(failures ? 1 : 0);
