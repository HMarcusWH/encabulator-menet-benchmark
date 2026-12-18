#!/usr/bin/env bash
# Compile every exported Lean pair under encabulator/lean/exports against the pinned Mathlib and print
# the axioms of EncabulatorConsumer.checked. Run scripts/setup_mathlib.sh first.
# Usage: scripts/compile_exports.sh [SET ...]   (sets: lie ramsey ramsey_feasible pilot; default all)
# Env: MATHLIB_DIR (default _lean/mathlib), BRIDGE_OUT (default _lean/bridge_out), JOBS (default 4),
#      OUT (default _lean/out: fresh logs; the committed compile.json/logs are not touched)
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
export ML=${MATHLIB_DIR:-$ROOT/_lean/mathlib} BR=${BRIDGE_OUT:-$ROOT/_lean/bridge_out} OUTROOT=${OUT:-$ROOT/_lean/out}
SETS=${*:-lie ramsey ramsey_feasible pilot}
mkdir -p "$OUTROOT"
one() {  # one export directory -> OUTROOT/<group>/<name>/{compile.json,consumer.log}
  d=$1; g=$(basename "$(dirname "$d")"); n=$(basename "$d"); o=$OUTROOT/$g/$n; rel=encwork/jobs/$g/$n
  mkdir -p "$o" "$ML/$rel"; cp "$d"/Encabulator*.lean "$ML/$rel/"
  cd "$ML"
  lake env bash -c "LEAN_PATH=\$LEAN_PATH:$BR:$o lean --root=$rel -o $o/EncabulatorExpected.olean $rel/EncabulatorExpected.lean" > "$o/expected.log" 2>&1; r1=$?
  lake env bash -c "LEAN_PATH=\$LEAN_PATH:$BR:$o lean --root=$rel $rel/EncabulatorConsumer.lean" > "$o/consumer.log" 2>&1; r2=$?
  ax=$(grep -o "'EncabulatorConsumer.checked' depends on axioms: .*" "$o/consumer.log" | sed 's/.*axioms: //')
  echo "{\"expected_rc\": $r1, \"consumer_rc\": $r2}" > "$o/compile.json"
  echo "$g/$n rc=$r1,$r2 axioms=$ax"
}
export -f one
for g in $SETS; do ls -d "$ROOT/encabulator/lean/exports/$g"/*/; done | sed 's:/$::' \
  | xargs -P "${JOBS:-4}" -I{} bash -c 'one "$@"' _ {} | tee "$OUTROOT.txt"
total=$(wc -l < "$OUTROOT.txt"); good=$(grep -c "rc=0,0 axioms=\[propext, Classical.choice, Quot.sound\]$" "$OUTROOT.txt" || true)
echo "$good of $total compiled with axioms [propext, Classical.choice, Quot.sound]"
[ "$good" = "$total" ]
