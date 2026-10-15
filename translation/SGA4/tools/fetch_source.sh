#!/usr/bin/env bash
# Fetch the French TeX of SGA 4 (F. Orgogozo's recomposition, git commit
# 71766d9 of 2024-07-30) into the gitignored source/SGA4/SGA4_orig/, then
# check every exposé file against the SHA-256 recorded in manifest.json.
#
#   translation/SGA4/tools/fetch_source.sh
#
# The French is not redistributed in this repository (see COPYRIGHT.md).
set -eu
REPO="$(cd "$(dirname "$0")/../../.." && pwd)"
DEST="$REPO/source/SGA4/SGA4_orig"
URL='http://www.normalesup.org/phare/gitweb?p=forgogozo/SGA4/.git;a=snapshot;h=71766d9;sf=tgz'
mkdir -p "$DEST/tree"
if [ ! -d "$DEST/tree/SGA4-HEAD-71766d9" ]; then
  curl -fsSL --max-time 300 -o "$DEST/SGA4-71766d9.tgz" "$URL"
  tmp="$(mktemp -d "$DEST/tree/extract.XXXXXX")"
  tar -xzf "$DEST/SGA4-71766d9.tgz" -C "$tmp"
  mv "$tmp"/SGA4-* "$DEST/tree/SGA4-HEAD-71766d9"
  rmdir "$tmp"
fi
python3 - "$REPO" <<'PY'
import hashlib, json, sys
from pathlib import Path
repo = Path(sys.argv[1])
man = json.loads((repo / "translation/SGA4/manifest.json").read_text())
root = repo / "source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9"
bad = 0
for e in man["exposes"]:
    h = hashlib.sha256((root / e["file"]).read_bytes()).hexdigest()
    if h != e["sha256"]:
        print(f"MISMATCH {e['file']}")
        bad += 1
print("source OK" if not bad else f"{bad} files differ from manifest.json")
sys.exit(1 if bad else 0)
PY
echo "Next: python3 translation/SGA4/tools/split_chunks.py"
