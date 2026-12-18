#!/usr/bin/env bash
# Build Menet's GraphLie library (fetched from arXiv) together with the characteristic-free extension
# in this directory, then print the axiom audits. Needs elan (https://github.com/leanprover/elan);
# the toolchain is Menet's pin, leanprover/lean4:v4.36.0. No Mathlib needed.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
ANC=$ROOT/third_party/menet-2612.26226v1
"$ROOT/scripts/fetch_menet_anc.sh" "$ANC"
B=$HERE/_build
rm -rf "$B"; cp -r "$ANC/anc/lean" "$B"
cp "$HERE/GraphLie/AnyCharacteristic.lean" "$HERE/GraphLie/VerifyAnyChar.lean" "$B/GraphLie/"
echo "import GraphLie.AnyCharacteristic" >> "$B/GraphLie.lean"
cp "$HERE/lake-manifest.json" "$B/"
cd "$B"
lake build
echo "== Menet's audit (GraphLie/Verify.lean)"
lake env lean GraphLie/Verify.lean
echo "== extension audit (GraphLie/VerifyAnyChar.lean)"
lake env lean GraphLie/VerifyAnyChar.lean
if grep -nE '\bsorry\b|\badmit\b|native_decide|^axiom ' GraphLie/*.lean GraphLie.lean; then echo "escape hatch found"; exit 1; fi
echo "OK"
