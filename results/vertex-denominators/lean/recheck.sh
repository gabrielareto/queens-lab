#!/usr/bin/env bash
# Run in the pinned Mathlib environment, e.g. lake env bash recheck.sh.
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cp "$base"/*.lean "$scratch"/
cd "$scratch"
export LEAN_PATH="$scratch:${LEAN_PATH:-}"
lean --version
lean --version | grep -q 'version 4.33.1,'
modules="Question Geometry Normalize Queens9Vertex Queens11Vertex Seeds FirstSteps Answer Direct LCM Verification Consequences"
for m in $modules; do
  echo "Compiling $m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
if [[ "${1:-}" == "--replay" ]]; then
  leanchecker --fresh -v Verification
  leanchecker -v Consequences
fi
printf 'All requested checks passed.\n'
