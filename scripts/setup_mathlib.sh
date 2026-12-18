#!/usr/bin/env bash
# Prepare the environment the Encabulator's lean_export output is pinned to, and compile its bridge modules.
#   Lean leanprover/lean4:v4.33.0-rc2 (commit d8b18978322de05a8f3dba51ef03cf5461676c17)
#   Mathlib 51e6992efd06126df61a496bebf8f49482a4e129 (prebuilt cache via `lake exe cache get`, about 7 GB)
# Needs elan and git. Usage: scripts/setup_mathlib.sh [DIR]   (default: _lean)
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
DIR=$(mkdir -p "${1:-$ROOT/_lean}" && cd "${1:-$ROOT/_lean}" && pwd)
MATHLIB_COMMIT=51e6992efd06126df61a496bebf8f49482a4e129
ML=$DIR/mathlib
if [ ! -d "$ML/.git" ]; then
  git init -q "$ML"
  git -C "$ML" remote add origin https://github.com/leanprover-community/mathlib4.git
fi
if [ "$(git -C "$ML" rev-parse HEAD 2>/dev/null || true)" != "$MATHLIB_COMMIT" ]; then
  git -C "$ML" fetch -q --depth 1 origin "$MATHLIB_COMMIT"
  git -C "$ML" checkout -q FETCH_HEAD
fi
cat "$ML/lean-toolchain"
cd "$ML"
lake exe cache get
mkdir -p "$ML/encwork/bridge" "$DIR/bridge_out"
for m in EncabulatorLinearSystem EncabulatorLinearProgram EncabulatorLinearProgramBounds; do
  cp "$ROOT/encabulator/lean/bridge/$m.lean" "$ML/encwork/bridge/"
  lake env lean --root=encwork/bridge -o "$DIR/bridge_out/$m.olean" "encwork/bridge/$m.lean"
  echo "built $m"
done
echo "MATHLIB_DIR=$ML  BRIDGE_OUT=$DIR/bridge_out"
