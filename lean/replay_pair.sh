#!/bin/sh
# From the repository lean directory, run "sh replay_pair.sh".
# As with any local build, inspect sources and use a trusted installation.
set -eu
cd "$(dirname "$0")"
base=$(mktemp -d)
trap 'rm -rf "$base"' EXIT
mkdir "$base/Queens"
cp lean-toolchain SixBands.lean MaskLists.lean BandsListChallenge.lean BandsListSolution.lean comparator-pair.json "$base/"
for name in Frame Score Cross Shadow; do cp "Queens/$name.lean" "$base/Queens/"; done
cd "$base"
export LEAN_NUM_THREADS=2
lean --version >&2
export LEAN_PATH=$PWD
goals="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Queens.SixBands.sharp_tail Queens.MaskLists.list_bound Queens.MaskLists.short_list"
for module in Queens.Frame Queens.Score Queens.Cross Queens.Shadow SixBands MaskLists BandsListChallenge BandsListSolution; do
  f=$(echo "$module"|tr . /)
  lean -o "$f.olean" "$f.lean" >&2
done
for module in SixBands MaskLists; do leanchecker --verbose "$module" >&2; done
leanexport BandsListChallenge -- $goals > challenge.ndjson
leanexport BandsListSolution -- $goals > solution.ndjson
lake comparator --config comparator-pair.json --challenge-from-export challenge.ndjson --solution-from-export solution.ndjson --paranoid --json
