// Reads a Solana transaction with the Lean code of this repository, compiled to WebAssembly (reader.wasm, next to this file).
// This file only carries text in and out. If the WebAssembly cannot be loaded or stops, you get an error: there is no second
// way to read a transaction here.
//
//   const reader = await loadReader();        // fails if the WebAssembly cannot be loaded
//   reader.read(text)                         // text: hex or base64
//   reader.read(text, { messageOnly: true })  // only the message, the part that is signed
//
// The answer is one of
//   { ok: true, title, understood, lines }    // title and lines: exactly what the command line tool prints
//   { ok: false, kind, message }              // kind: "refused", "not-text" or "empty"
// `read` throws if the engine stops with an error. The next call then starts with a fresh one.

/** SHA-256 of reader.wasm. The browser refuses another file. web/build.sh fills it in. */
export const wasmHash = "sha256-jv8gW4xK3KnlJ8FG9LjVkBxgcbr+2xfhT6WoX4kWJAA=";

// Memory of WebAssembly never shrinks. Above this size the engine is replaced after the answer.
const largest = 64 * 1024 * 1024;

async function load() {
  // The hash in the address: a browser that kept an older reader.wasm does not take it for this one.
  const response = await fetch(new URL(`./reader.wasm?${encodeURIComponent(wasmHash)}`, import.meta.url), { integrity: wasmHash });
  if (!response.ok) throw new Error(`reader.wasm: ${response.status}`);
  return WebAssembly.compile(await response.arrayBuffer());
}

/** One engine: a memory of its own, started. */
export function newEngine(module) {
  // The engine gets nothing from the outside world: its memory may grow, there are no environment variables, the clock stands still
  // (C++ asks for both while it starts), and anything else that it calls ends it.
  let engine;
  const known = {
    emscripten_notify_memory_growth: () => {},
    environ_sizes_get: () => 52, // "not supported"
    clock_time_get: (id, precision, at) => { new DataView(engine.memory.buffer).setBigUint64(at >>> 0, 0n, true); return 0; },
  };
  const imports = {};
  for (const { module: from, name } of WebAssembly.Module.imports(module))
    (imports[from] ??= {})[name] = known[name] ?? (() => { throw new Error(`the engine called ${name}`); });
  engine = new WebAssembly.Instance(module, imports).exports;
  engine._initialize();
  engine.reader_start();
  return engine;
}

function ask(engine, text, messageOnly) {
  const bytes = new TextEncoder().encode(text);
  const room = engine.reader_room(bytes.length) >>> 0;
  new Uint8Array(engine.memory.buffer).set(bytes, room);
  const answer = engine.reader_read(room, bytes.length, messageOnly ? 1 : 0);
  const start = engine.reader_bytes(answer) >>> 0, size = engine.reader_size(answer) >>> 0;
  const said = new TextDecoder("utf-8", { fatal: true }).decode(new Uint8Array(engine.memory.buffer, start, size));
  engine.reader_free(answer);
  return said;
}

/** Takes the answer of `TxReader.web` apart: the kind, the number of lines, the lines. */
function unpack(said) {
  const [kind, count, ...lines] = said.split("\n");
  if (count !== String(lines.length)) throw new Error("the answer is not whole");
  if (kind === "understood" || kind === "not understood") {
    const [title, ...rest] = lines;
    if (rest.length > 0) return { ok: true, title, understood: kind === "understood", lines: rest };
  }
  if ((kind === "refused" || kind === "not-text" || kind === "empty") && lines.length === 1) return { ok: false, kind, message: lines[0] };
  throw new Error("an answer of an unknown kind");
}

/** `module` is for tests: a compiled reader.wasm, instead of loading it. */
export async function loadReader(module) {
  module ??= await load();
  let engine = newEngine(module);
  return {
    read(text, { messageOnly = false } = {}) {
      if (typeof text !== "string") throw new TypeError("the text is not a string");
      try {
        engine ??= newEngine(module);
        const result = unpack(ask(engine, text, messageOnly));
        if (engine.memory.buffer.byteLength > largest) engine = null;
        return result;
      } catch (error) {
        engine = null;
        throw new Error("The reader stopped with an error and gives no answer.", { cause: error });
      }
    },
  };
}
