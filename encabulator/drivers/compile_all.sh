#!/bin/bash
# usage: compile_all.sh LISTFILE OUTROOT JOBS   (LISTFILE: one proof-record JSON path per line)
LIST=$1; ROOT=$2; J=${3:-3}
mkdir -p "$ROOT"
cat "$LIST" | xargs -P "$J" -I{} bash -c 'f={}; t=$(basename $f .json); o='"$ROOT"'/$t; "$(dirname "$(readlink -f "$0")")"/lean_compile_export.sh $f $o > /dev/null 2>&1; echo "$t $(cat $o/compile.json 2>/dev/null)"' >> "$ROOT/results.txt"
echo ALL_DONE >> "$ROOT/results.txt"
