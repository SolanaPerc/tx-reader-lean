#!/usr/bin/env bash
# Gives every input of tests/compare.mjs to the network's own readers too. Needs Rust; run scripts/check.sh first.
#   bash scripts/check-network.sh
# The rule: what this library reads, both of them read, and solana-sdk with the same fields. What it refuses, both refuse, except
# for an address that is listed twice and for more than 1232 or 4096 bytes, which the network checks later (transaction_limits.rs, see Message.lean).
set -euo pipefail
export PATH=$HOME/.cargo/bin:$PATH
cd "$(dirname "$0")/.."
OUT=build/network
BIN=.lake/build/bin
rm -rf "$OUT"; mkdir -p "$OUT"
(cd tests/network && cargo build --release --locked)
node tests/compare.mjs $BIN/tx-reader-tests $BIN/tx-reader "$OUT/inputs" | tail -n 1
$BIN/tx-reader-tests --fields < "$OUT/inputs" > "$OUT/ours"
tests/network/target/release/network-readers < "$OUT/inputs" > "$OUT/theirs"
node -e '
  const lines = (f) => require("fs").readFileSync(process.argv[1] + "/" + f, "utf8").split("\n").slice(0, -1);
  const ours = lines("ours"), theirs = lines("theirs"), inputs = lines("inputs");
  let read = 0, refused = 0, later = 0, bad = 0;
  ours.forEach((us, i) => {
    const at = theirs[i].indexOf(" "), validator = theirs[i].slice(0, at) === "read", sdk = theirs[i].slice(at + 1);
    let good;
    if (!us.startsWith("refused ")) { good = validator && us.split(" ").slice(0, 6).join(" ") === sdk; read++; }
    else if (sdk !== "refused" && us === "refused duplicateAccount") { const keys = sdk.split(" ")[3].split(","); good = new Set(keys).size < keys.length; later++; }
    else if (sdk !== "refused" && us === "refused tooLong") { good = inputs[i].length / 2 > (inputs[i].startsWith("81") ? 4096 : 1232); later++; }
    else { good = !validator && sdk === "refused"; refused++; }
    if (!good && bad++ < 20) console.log("DIFFERENT: " + inputs[i] + "\n  ours: " + us + "\n  theirs: " + theirs[i]);
  });
  if (theirs.length !== inputs.length || ours.length !== inputs.length) bad++;
  console.log(`${inputs.length} inputs: ${read} read by all three with the same fields, ${refused} refused by all three, ${later} refused here for an address listed twice or for the size, ${bad} different`);
  process.exit(bad ? 1 : 0);' "$OUT"
