#!/usr/bin/env bash
# Builds web/dist (reader.wasm, reader.mjs, SHA256SUMS) from nothing:
#   bash web/build.sh
# Needs elan, git, Node.js, Python 3 (for emscripten) and, the first time, the network. It installs the official emscripten SDK in
# ~/emsdk if it is not there (EMSDK=... for another place) and gets the source of Lean's runtime at the tag of lean-toolchain.
# Everything else is made new in build/web on every run, so two runs give the same bytes.
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
EMSCRIPTEN_VERSION=7.0.5
EMSDK=${EMSDK:-$HOME/emsdk}
OUT=build/web
fail() { echo "FAIL: $*"; exit 1; }

[ -d "$EMSDK" ] || git clone -q --branch $EMSCRIPTEN_VERSION https://github.com/emscripten-core/emsdk "$EMSDK"
[ -x "$EMSDK/upstream/emscripten/emcc" ] || { "$EMSDK/emsdk" install $EMSCRIPTEN_VERSION && "$EMSDK/emsdk" activate $EMSCRIPTEN_VERSION; } > /dev/null
grep -qx "\"$EMSCRIPTEN_VERSION\"" "$EMSDK/upstream/emscripten/emscripten-version.txt" || fail "$EMSDK is not emscripten $EMSCRIPTEN_VERSION"

LEAN=$(lean --print-prefix)
TAG=$(cut -d: -f2 lean-toolchain)
COMMIT=$(lean --version | grep -oE 'commit [0-9a-f]{40}' | cut -d' ' -f2)
SOURCE=build/lean4-$TAG
if [ ! -d "$SOURCE" ]; then
  git -c advice.detachedHead=false clone -q --depth 1 --filter=blob:none --sparse --branch "$TAG" https://github.com/leanprover/lean4 "$SOURCE"
  git -C "$SOURCE" sparse-checkout set src/runtime src/include src/util
fi
[ "$(git -C "$SOURCE" rev-parse HEAD)" = "$COMMIT" ] || fail "$SOURCE is not the source of $(lean --version)"
[ -z "$(git -C "$SOURCE" status --porcelain)" ] || fail "$SOURCE was changed"

rm -rf "$OUT" web/dist; mkdir -p "$OUT" web/dist
lake build WebReader > "$OUT/lake.log" 2>&1 || { tail -n 40 "$OUT/lake.log"; fail "lake build"; }

export EM_CONFIG=$EMSDK/.emscripten EM_CACHE=$PWD/$OUT/cache EMCC_CORES=8 LC_ALL=C TZ=UTC
node web/build.mjs "$LEAN" "$SOURCE" "$EMSDK" "$OUT"

install -m 644 "$OUT/reader.wasm" web/dist/reader.wasm
HASH=$(openssl dgst -sha256 -binary web/dist/reader.wasm | base64)
sed "s|@WASM_HASH@|$HASH|" web/reader.mjs > web/dist/reader.mjs
(cd web/dist && sha256sum reader.mjs reader.wasm > SHA256SUMS && cat SHA256SUMS)
node -e '
  const zlib = require("zlib"), b = require("fs").readFileSync("web/dist/reader.wasm");
  console.log(`reader.wasm: ${b.length} bytes, ${zlib.gzipSync(b, { level: 9 }).length} with gzip, ${zlib.brotliCompressSync(b).length} with brotli`);'
