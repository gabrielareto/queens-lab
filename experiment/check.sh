#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
compiler="${CXX:-g++}"
for program in direct centro tiny odd_oracle; do
    "$compiler" -std=c++17 -Wall -Wextra -Werror -O1 -fsanitize=undefined \
      -fno-sanitize-recover=all "$program.cpp" -o "$tmp/$program"
done
"$tmp/tiny"
"$tmp/odd_oracle"
python3 -B compare.py "$tmp/centro" "$tmp/direct" > "$tmp/smoke.csv"
python3 -B results.py "$tmp/smoke.csv"
python3 -B subsets.py "$tmp"
