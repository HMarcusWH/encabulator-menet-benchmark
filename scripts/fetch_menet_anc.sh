#!/usr/bin/env bash
# Download the ancillary files of arXiv:2612.26226v1 (Menet) and check them against pinned SHA-256 sums.
# They are not redistributed here. Usage: scripts/fetch_menet_anc.sh [DEST]   (default: third_party/menet-2612.26226v1)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(dirname "$HERE")
DEST=${1:-$ROOT/third_party/menet-2612.26226v1}
if [ -f "$DEST/anc/lean/GraphLie.lean" ] && (cd "$DEST" && sha256sum --quiet -c "$HERE/menet_anc.sha256"); then
  echo "already present and verified: $DEST/anc"; exit 0
fi
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
curl -sSfL -o "$TMP/src.tar.gz" https://arxiv.org/src/2612.26226v1
mkdir -p "$TMP/x" "$DEST"
tar -xzf "$TMP/src.tar.gz" -C "$TMP/x" anc
(cd "$TMP/x" && sha256sum -c "$HERE/menet_anc.sha256")
rm -rf "$DEST/anc"; cp -r "$TMP/x/anc" "$DEST/anc"
echo "verified: $DEST/anc"
