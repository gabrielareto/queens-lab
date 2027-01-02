#!/bin/bash
# Needs the .olean files of the finite reduction on LEAN_PATH or in this directory.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
export LC_ALL=C
export LEAN_PATH="$src:${LEAN_PATH:-}"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$src"
lean --version
for f in IntData AnchorData LocalTest Bundle IntLemma Anchor IntegralCert Packing Evaluation Elementary ReflectCert LogSound; do
  echo "Checking $f"
  lean -j1 -o "$f.olean" "$f.lean"
done
python3 -B make_log.py "$tmp"
(
  cd "$tmp"
  export LEAN_PATH="$tmp:$LEAN_PATH"
  bash "$src/batches.sh" | sort
  echo "Checking LogTables"
  lean -j1 -o LogTables.olean LogTables.lean
)
cp "$tmp/LogTables.olean" .
# Downstream imports need the 96 small proof objects, never the temporary source.
mkdir -p LogBatch
cp "$tmp"/LogBatch/B*.olean LogBatch/
echo "Checking LogDone"
lean -j1 -o LogDone.olean LogDone.lean
echo "Checking LogMeans"
lean -j1 -o LogMeans.olean LogMeans.lean
echo "Checking five negative controls"
python3 -B negative_log.py
