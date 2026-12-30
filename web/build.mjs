// The second half of web/build.sh: C to WebAssembly, linking only what is used. See web/README.md.
//   node web/build.mjs LEAN-TOOLCHAIN LEAN-SOURCE EMSDK OUT
import fs from "node:fs";
import path from "node:path";
import { execFile, execFileSync } from "node:child_process";
import { promisify } from "node:util";

const [lean, source, emsdk, out] = process.argv.slice(2);
const run = promisify(execFile);
const big = { maxBuffer: 1 << 30 };
const emxx = `${emsdk}/upstream/emscripten/em++`, emcc = `${emsdk}/upstream/emscripten/emcc`, nm = `${emsdk}/upstream/bin/llvm-nm`;
const stop = (text) => { console.error("FAIL: " + text); process.exit(1); };
const jobs = 8;
async function each(list, work) {
  const left = [...list];
  await Promise.all(Array.from({ length: jobs }, async () => { while (left.length) await work(left.shift()); }));
}
const files = (dir, end) => fs.readdirSync(dir, { recursive: true }).map(String).filter((f) => f.endsWith(end)).sort();
for (const d of ["c", "o", "include/lean"]) fs.mkdirSync(`${out}/${d}`, { recursive: true });

// ---- flags ----

// Lean's own settings for its runtime (src/CMakeLists.txt), without threads, GMP and mimalloc: LEAN_MULTI_THREAD, LEAN_USE_GMP and
// LEAN_MIMALLOC are not set. `-include mutex`: runtime/thread.h needs it when LEAN_MULTI_THREAD is not set.
fs.copyFileSync(`${lean}/include/lean/version.h`, `${out}/include/lean/version.h`);
fs.writeFileSync(`${out}/include/lean/config.h`, "#pragma once\n#include <lean/version.h>\n#define LEAN_IS_STAGE0 0\n");
const common = ["-DNDEBUG", "-DLEAN_EMSCRIPTEN", "-DLEAN_EXPORTING", `-I${out}/include`, `-I${source}/src/include`, `-I${source}/src`,
  "-ffunction-sections", "-fdata-sections", "-fvisibility=hidden", "-fno-ident", `-ffile-prefix-map=${out}=.`, `-ffile-prefix-map=${source}=lean4`];
const forC = ["-Oz", ...common];
const forRuntime = ["-O2", "-std=c++20", "-include", "mutex", ...common];
const stack = 4 * 1024 * 1024;
const linking = ["-sSTANDALONE_WASM", "--no-entry", "-sALLOW_MEMORY_GROWTH", "-sMAXIMUM_MEMORY=2GB", `-sSTACK_SIZE=${stack}`, `-sINITIAL_MEMORY=${2 * stack}`,
  "-sMALLOC=dlmalloc", "-Wl,--stack-first", "-Wl,--error-limit=0"];

// ---- the runtime ----

// Not linked: io.cpp, process.cpp, libuv, openssl, cadical, init_module.cpp (web/glue.cpp takes its place) and what only these need.
const runtime = ["alloc", "apply", "byteslice", "compact", "debug", "exception", "hash", "interrupt", "memory", "mpn", "mpz", "mutex", "object", "object_ref",
  "platform", "sharecommon", "stackinfo", "thread", "utf8"];
fs.writeFileSync(`${out}/include/githash.h`, `#define LEAN_GITHASH "${execFileSync("git", ["-C", source, "rev-parse", "HEAD"], { encoding: "utf8" }).trim()}"\n`);
await each(runtime, (f) => run(emxx, [...forRuntime, "-c", `${source}/src/runtime/${f}.cpp`, "-o", `${out}/o/runtime-${f}.o`], big));
await run(emxx, [...forRuntime, "-c", "web/glue.cpp", "-o", `${out}/o/glue.o`], big);

// ---- the library: what lake wrote ----

const ours = ["WebReader", "TxReader.Tool", "TxReader.Input", "TxReader.Text", "TxReader.Say", "TxReader.Parse", "TxReader.Message"];
for (const m of ours) fs.copyFileSync(`.lake/build/ir/${m.replaceAll(".", "/")}.c`, `${out}/c/${m}.c`);

// Lean writes this C on a machine of 64 bits. A number that fits in a pointer there and not here (from 2^31) would be cut or
// counted wrongly, so there must be none, but for UInt32.size and UInt64.size, constants that are made once and kept for ever.
function look(m) {
  const text = fs.readFileSync(`${out}/c/${m}.c`, "utf8");
  for (const [found, digits] of text.matchAll(/(?:\(\(size_t\)\(|lean_unsigned_to_nat\(|lean_cstr_to_nat\(")(\d+)/g))
    if (BigInt(digits) >= 2n ** 31n) numbers.push(`${m}: ${found}`);
}
const numbers = [];

const compile = (m) => run(emcc, [...forC, "-c", `${out}/c/${m}.c`, "-o", `${out}/o/${m}.o`], big);
await each(ours, compile);
ours.forEach(look);

// ---- the parts of Init that are used ----

// The name of a module in C, as in Lean.Name.mangle: `_` is doubled, `.` becomes `_`.
const inC = (m) => m.replaceAll("_", "__").replaceAll(".", "_");
const lib = `${lean}/src/lean`;
const modules = new Map(files(lib + "/Init", ".lean").map((f) => ["Init." + f.slice(0, -5).replaceAll(path.sep, ".")]).concat([["Init"]]).map(([m]) => [inC(m), m]));

// Which module defines a symbol: from the libInit.a that comes with Lean.
const definedIn = new Map();
{
  let symbols = [], owner = null;
  const close = () => { for (const s of symbols) definedIn.set(s, owner); symbols = []; owner = null; };
  for (const line of (await run(nm, ["--defined-only", `${lean}/lib/lean/libInit.a`], big)).stdout.split("\n")) {
    if (line.endsWith(":")) { close(); continue; }
    const [, , s] = line.split(" ");
    if (!s) continue;
    if (s.startsWith("initialize_")) owner = modules.get(s.slice(11)) ?? stop(`no source for ${s}`);
    else symbols.push(s);
  }
  close();
}

// The order in which the modules start: imports first.
const order = [];
{
  const seen = new Set();
  const visit = (m) => {
    if (seen.has(m)) return;
    seen.add(m);
    const text = fs.readFileSync(`${lib}/${m.replaceAll(".", "/")}.lean`, "utf8").replace(/\/-[^]*?-\//g, "");
    for (const line of text.split("\n")) {
      const found = line.match(/^(?:(?:public|private|meta) )*import (?:all )?(\S+)/);
      if (found) visit(found[1]);
      else if (line.trim() && !/^(module|prelude|--.*)\b/.test(line.trim()) && !line.startsWith("--")) break;
    }
    order.push(m);
  };
  visit("Init");
}

const used = new Set();
const isStart = /^(runtime_|meta_)?initialize_/;
async function link(target, flags) {
  const objects = [...runtime.map((f) => `runtime-${f}`), "glue", "start", ...ours, ...order.filter((m) => used.has(m))].map((f) => `${out}/o/${f}.o`);
  try { await run(emxx, [...flags, ...linking, ...objects, "-o", target], big); return []; }
  catch (e) {
    const missing = [...new Set([...e.stderr.matchAll(/undefined symbol: (\S+)/g)].map((m) => m[1]))].sort();
    if (!missing.length) stop(e.stderr);
    return missing;
  }
}

// Start code of modules that are not linked does nothing; the start of `Init` starts those that are, imports first. A module that is not
// linked cannot be missed: each use of anything in it is an undefined symbol, and then it is linked.
async function writeStart(missing) {
  const linked = order.filter((m) => used.has(m)), skipped = missing.filter((s) => s !== "initialize_Init");
  fs.writeFileSync(`${out}/c/start.c`, [
    "#include <lean/lean.h>",
    ...skipped.map((s) => `lean_object* ${s}(uint8_t builtin) { return lean_io_result_mk_ok(lean_box(0)); }`),
    ...linked.map((m) => `lean_object* initialize_${inC(m)}(uint8_t builtin);`),
    "lean_object* initialize_Init(uint8_t builtin) {",
    "  static bool started = false;",
    "  if (started) return lean_io_result_mk_ok(lean_box(0));",
    "  started = true;",
    "  lean_object* r;",
    ...linked.map((m) => `  r = initialize_${inC(m)}(builtin); if (lean_io_result_is_error(r)) return r; lean_dec_ref(r);`),
    "  return lean_io_result_mk_ok(lean_box(0));",
    "}", ""].join("\n"));
  await compile("start");
}

const starts = new Set();
await writeStart([]);
for (let round = 1; ; round++) {
  const missing = await link(`${out}/try.wasm`, ["-O0"]);
  const more = new Set();
  let changed = false;
  for (const s of missing) {
    if (isStart.test(s)) { if (!starts.has(s)) { starts.add(s); changed = true; } continue; }
    more.add(definedIn.get(s) ?? stop(`nothing defines ${s}`));
  }
  if (!missing.length) break;
  if (!changed && [...more].every((m) => used.has(m))) stop(`still missing: ${missing.join(" ")}`);
  console.log(`round ${round}: ${missing.length} names missing, ${more.size} more modules of Init`);
  await each(more, async (m) => {
    // The same compiler and the same source as Lean's own libInit.a.
    const setup = `${out}/c/${m}.json`;
    fs.writeFileSync(setup, JSON.stringify({ plugins: [], package: null, options: {}, name: m, isModule: true, importArts: {}, dynlibs: [] }));
    await run(`${lean}/bin/lean`, [`--setup=${setup}`, `${lib}/${m.replaceAll(".", "/")}.lean`, "-c", `${out}/c/${m}.c`], big);
    look(m);
    await compile(m);
    used.add(m);
  });
  const defined = new Set([...used].flatMap((m) => ["", "runtime_", "meta_"].map((p) => `${p}initialize_${inC(m)}`)));
  await writeStart([...starts].filter((s) => !defined.has(s)).sort());
}
console.log(`${used.size} of ${order.length} modules of Init are used: ${order.filter((m) => used.has(m)).join(" ")}`);
const known = ['Init.Prelude: lean_cstr_to_nat("18446744073709551616', 'Init.Prelude: lean_cstr_to_nat("4294967296'];
if (numbers.some((n) => !known.includes(n))) stop(`numbers from 2^31 in the C code, see above: ${numbers.sort().join("; ")}`);

const missing = await link(`${out}/reader.wasm`, ["-Oz"]);
if (missing.length) stop(`missing in the last step: ${missing.join(" ")}`);
