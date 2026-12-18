#!/bin/bash
# usage: lean_compile_export.sh EXPORT_JSON OUTDIR
# Writes the two files of one lean_export result verbatim and compiles them against the pinned Mathlib
# (toolchain from mathlib/lean-toolchain) plus the Encabulator bridge oleans.
set -u
export PATH=$HOME/.elan/bin:$PATH
ML=${MATHLIB_DIR:?set MATHLIB_DIR to the Mathlib checkout (see scripts/setup_mathlib.sh)}
BR=${BRIDGE_OUT:-$ML/../bridge_out}
J=$1; OUT=$2
REL=encwork/jobs/$(basename "$OUT")
mkdir -p "$ML/$REL" "$OUT"
${PYTHON:-python3} -I -c "
import json,sys
d=json.load(open(sys.argv[1])); r=d.get('result',d); r=r.get('export',r); r=r.get('result',r)
for k,v in r['files'].items(): open(sys.argv[2]+'/'+k,'w').write(v)
" "$J" "$ML/$REL"
cd "$ML"
s=$(date +%s.%N)
lake env bash -c "LEAN_PATH=\$LEAN_PATH:$BR:$OUT lean --root=$REL -o $OUT/EncabulatorExpected.olean $REL/EncabulatorExpected.lean" > "$OUT/expected.log" 2>&1; r1=$?
lake env bash -c "LEAN_PATH=\$LEAN_PATH:$BR:$OUT lean --root=$REL $REL/EncabulatorConsumer.lean" > "$OUT/consumer.log" 2>&1; r2=$?
e=$(date +%s.%N)
cp "$ML/$REL"/*.lean "$OUT/"
echo "{\"expected_rc\": $r1, \"consumer_rc\": $r2, \"seconds\": $(python3 -c "print(round($e-$s,1))")}" > "$OUT/compile.json"
cat "$OUT/compile.json"
