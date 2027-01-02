#!/usr/bin/env bash
# Run in the spectral proof directory, with Lean and pinned Mathlib prepared.
set -euo pipefail
cd "$(dirname "$0")"
obj=$(mktemp -d .proof.XXXXXXXXX)
trap 'rm -rf -- "$obj"' EXIT
export LEAN_PATH="$PWD/$obj:${LEAN_PATH:-}"
lean --version
for f in SpectralATarget SpectralA; do
  echo "Checking $f"
  lean -j2 -o "$obj/$f.olean" "$f.lean" | tee "$obj/$f.log"
done
test "$(grep -c 'depends on axioms:' "$obj/SpectralA.log")" -eq 22
test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$obj/SpectralA.log")" -eq 22
echo "PASS. Both modules checked. All 22 axiom reports match."
