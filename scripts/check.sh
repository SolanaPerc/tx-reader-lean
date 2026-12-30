#!/usr/bin/env bash
# Build, check the proofs and run the tests, in one command:
#   bash scripts/check.sh
# 1. lake build: the library with all proofs, the command line tool and the test program
# 2. every claim in TxReader/Statements.lean has a proof (scripts/Axioms.lean), and no proof uses an axiom other than propext,
#    Classical.choice and Quot.sound
# 3. no sorry, admit, native_decide, bv_decide, axiom, partial, unsafe, extern, implemented_by, csimp, opaque or
#    skipKernelTC in any Lean file
# 4. Lean's own second check of the compiled proofs (leanchecker)
# 5. the tests against @solana/web3.js and, for version 1, Kit (tests/compare.mjs) and the example of the README
# 6. how long one transaction takes
# Needs elan and node with npm. The first run downloads Lean and the npm packages pinned in tests/package-lock.json.
# Logs go to build/check/.
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
LOG=build/check
BIN=.lake/build/bin
mkdir -p "$LOG"
t0=$(date +%s)
step() { echo; echo "=== $* ($(( $(date +%s) - t0 )) s)"; }
fail() { echo "FAIL: $*"; exit 1; }

step "1. lake build"
lake build TxReader tx-reader tx-reader-tests > "$LOG/lake-build.log" 2>&1 || { tail -n 40 "$LOG/lake-build.log"; fail "lake build"; }
grep -o 'Build completed successfully[^.]*' "$LOG/lake-build.log"
if grep -n '^warning' "$LOG/lake-build.log"; then fail "warnings in the build"; fi

step "2. claims and axioms"
claims=$(grep -oE '^def [A-Z][A-Za-z0-9]* : Prop' TxReader/Statements.lean | cut -d' ' -f2)
for c in $claims; do
  p=$(echo "${c:0:1}" | tr 'A-Z' 'a-z')${c:1}
  grep -qx "example : TxReader.$c := TxReader.$p" scripts/Axioms.lean || fail "$c is not in scripts/Axioms.lean"
  grep -qx "#print axioms TxReader.$p" scripts/Axioms.lean || fail "$p is not in scripts/Axioms.lean"
done
lake env lean scripts/Axioms.lean > "$LOG/axioms.log" 2>&1 || { cat "$LOG/axioms.log"; fail "scripts/Axioms.lean"; }
awk -v asked="$(echo "$claims" | wc -l)" '
  /does not depend on any axioms/ { n++; next }
  /depends on axioms:/ {
    n++
    s = $0; sub(/.*depends on axioms: \[/, "", s); sub(/\].*/, "", s)
    k = split(s, ax, /, */)
    for (i = 1; i <= k; i++)
      if (ax[i] != "propext" && ax[i] != "Classical.choice" && ax[i] != "Quot.sound") { print "bad axiom: " $0; bad++ }
    next
  }
  NF { print "unexpected output: " $0; bad++ }
  END {
    printf "%d of %d claims proved, axioms within [propext, Classical.choice, Quot.sound]\n", n, asked
    exit (bad > 0 || n != asked)
  }' "$LOG/axioms.log" || fail "axioms, see $LOG/axioms.log"

step "3. no shortcuts in the Lean files"
files=$(git ls-files --cached --others --exclude-standard '*.lean')
if grep -nwE 'sorry|admit|native_decide|bv_decide|axiom|partial|unsafe|extern|implemented_by|csimp|opaque|skipKernelTC' $files; then fail "found above"; fi
echo "none in $(echo "$files" | wc -l) files"

step "4. second check of the compiled proofs"
lake env leanchecker $(git ls-files "TxReader.lean" "TxReader/*.lean" | sed "s,/,.,g; s,.lean$,,") > "$LOG/leanchecker.log" 2>&1 || { tail -n 20 "$LOG/leanchecker.log"; fail "leanchecker"; }
echo "leanchecker accepts all $(git ls-files "TxReader.lean" "TxReader/*.lean" | wc -l) modules of the library"

step "5. tests"
[ -d tests/node_modules ] || (cd tests && npm ci --ignore-scripts --no-audit --no-fund > "../$LOG/npm.log" 2>&1) || fail "npm ci, see $LOG/npm.log"
rm -f "$LOG/inputs"
node tests/compare.mjs $BIN/tx-reader-tests $BIN/tx-reader "$LOG/inputs" 2>&1 | tee "$LOG/compare.log" || fail "tests/compare.mjs"
status=0
$BIN/tx-reader < tests/example.txt > "$LOG/example.out" || status=$?
[ $status = 3 ] || fail "the example ended with $status instead of 3"
diff tests/example.out "$LOG/example.out" || fail "the example of the README"
echo "the example of the README is as written there"

step "6. speed"
for v1 in false true; do
  if $v1; then echo "version 1:"; else echo "legacy and version 0:"; fi
  node -e '
    for (const t of JSON.parse(require("fs").readFileSync("tests/transactions.json", "utf8")))
      if ((t.version === 1) === (process.argv[1] === "true")) console.log(Buffer.from(t.base64, "base64").toString("hex"))' $v1 | $BIN/tx-reader-tests --speed
done

step "all checks passed"
