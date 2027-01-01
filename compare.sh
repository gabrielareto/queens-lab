#!/usr/bin/env bash
# Run with "lake env bash compare.sh OUTPUT" after building Challenge and Solution.
set -euo pipefail
out=${1:?Use a fresh output directory}
mkdir "$out"
out=$(cd "$out" && pwd)
primitives=(Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
 Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
 List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
 Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound)
for m in Challenge Solution; do
  leanexport "$m" -- "${primitives[@]}" OddQueens.entry_bound > "$out/$m.ndjson"
  test -s "$out/$m.ndjson"
done
cp comparator.json lean-toolchain "$out/"
cd "$out"
sha256sum Challenge.ndjson Solution.ndjson
lake comparator --config comparator.json --challenge-from-export Challenge.ndjson \
  --solution-from-export Solution.ndjson --paranoid --json > comparator-result.json
cat comparator-result.json
