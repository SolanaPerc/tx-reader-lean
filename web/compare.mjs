// For web/check.mjs: gives texts to the engine and compares its answers with what the native tool printed.
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { loadReader } from "./dist/reader.mjs";

// What the tool prints and how it ends, from the engine's answer.
function asTool(r) {
  if (r.ok) return `${[r.title, ...r.lines].join("\n")}\nstatus ${r.understood ? 0 : 3}`;
  if (r.kind === "refused") return `REFUSED: ${r.message}\nstatus 1`;
  if (r.kind === "not-text") return `${r.message}\nstatus 2`;
  if (r.kind === "empty") return "usage\nstatus 2";
  return "no answer";
}

/** The differences, as text. `asks` is a list of [text, messageOnly], `wanted` what the tool printed for each. */
export function differences(reader, asks, wanted) {
  const found = [];
  asks.forEach(([text, messageOnly], i) => {
    let got;
    try { got = asTool(reader.read(text, { messageOnly })); } catch (e) { got = `error: ${e.cause ?? e}`; }
    if (got !== wanted[i]) found.push(`${messageOnly ? "message " : ""}${text.slice(0, 3000)}\n  tool:   ${wanted[i].slice(0, 400)}\n  engine: ${got.slice(0, 400)}`);
  });
  return found;
}

/** The same with `n` engines side by side. */
export async function differencesInParallel(module, asks, wanted, n) {
  const size = Math.ceil(asks.length / n);
  const parts = await Promise.all(Array.from({ length: n }, (_, i) => new Promise((done, failed) => {
    const part = [i * size, (i + 1) * size];
    const worker = new Worker(new URL(import.meta.url), { workerData: { module, asks: asks.slice(...part), wanted: wanted.slice(...part) } });
    worker.once("message", done); worker.once("error", failed);
  })));
  if (parts.reduce((sum, p) => sum + p.compared, 0) !== asks.length) throw new Error("not all were compared");
  return parts.flatMap((p) => p.found);
}

if (!isMainThread && workerData?.asks) {
  const { module, asks, wanted } = workerData;
  parentPort.postMessage({ found: differences(await loadReader(module), asks, wanted), compared: asks.length });
}
