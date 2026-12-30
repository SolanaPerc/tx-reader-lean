# The reader in a web page

`web/dist` is this library compiled to WebAssembly, for a page where anybody pastes a transaction and reads it. It runs in the
visitor's browser, and the transaction does not leave it.

```js
import { loadReader } from "./reader.mjs";           // reader.wasm lies next to it
const reader = await loadReader();                    // throws if the WebAssembly cannot be loaded
reader.read(text);                                    // hex or base64
reader.read(text, { messageOnly: true });             // only the message, the part that is signed
// { ok: true, title, understood, lines }  or  { ok: false, kind: "refused" | "not-text" | "empty", message }
```

`title` is the first line of the command line tool and `lines` are all the others, in order. `message` is the reason without the word
"REFUSED". `read` throws if the engine stops with an error, and starts a fresh one for the next call; the page has to show
that as an error. There is no second reader in JavaScript to fall back on.

**What is the same Lean code.** Everything from the pasted text to the lines: `TxReader.answer` in
[`TxReader/Tool.lean`](../TxReader/Tool.lean), with the white space, the limit of length, hex and base64, the reading, the refusals
and the wording. The command line tool calls the same function. [`WebReader.lean`](WebReader.lean) only joins the answer into one
string, [`glue.cpp`](glue.cpp) passes strings in and out, and [`reader.mjs`](reader.mjs) splits the lines again and checks their number.

**What is not proved.** The proofs are about the Lean code. Lean's compiler, its runtime, the WebAssembly build, `glue.cpp`,
`reader.mjs`, the browser and the page around it are not proved; they are tested as described below.

## Build it

```
bash web/build.sh
```

It takes the C code that Lean writes for this library and for the parts of `Init` that are used (13 of 668 modules, found by the
linker), and Lean's own runtime at the tag of `lean-toolchain`, and compiles them with emscripten 7.0.5. No source of Lean is
changed. There are no threads, so the page needs no special headers, and no GMP: large numbers use Lean's own code for that. Files,
processes and sockets are not linked. The content policy `script-src 'self' 'wasm-unsafe-eval'` is enough.

Two builds give the same bytes; the hashes are in `web/dist/SHA256SUMS`. `reader.mjs` holds the hash of its `reader.wasm`, and the
browser refuses another one. So copy both files together, and do not change either. The hash is also in the address that
`reader.mjs` asks for (`reader.wasm?sha256-...`), so that a browser does not take an older `reader.wasm` out of its memory.

## Check it

```
bash scripts/check.sh      # also writes the inputs of the tests to build/check/inputs
node web/check.mjs
node web/browser.mjs PATH-TO-playwright
```

`check.mjs` compares the whole text and the way it ends with the native code, for all 37053 inputs of the tests in hex, in base64 and
as a message alone, and for about 13000 more: 3000 transfers with random numbers, white space, text that is neither, the largest
size. It also checks that memory does not grow, that a Lean panic or a full stack is an error and never an answer, and that it
notices when one letter in the engine is changed. `browser.mjs` opens `web/dist` in Chromium under the content policy above.
