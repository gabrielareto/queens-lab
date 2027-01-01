#!/usr/bin/env bash
# Standalone fallback for exported data. This does not run Comparator or attest a result.
set -euo pipefail
out=${1:?Pass the directory containing the exported Solution.ndjson}
cd "$out"
test -s Solution.ndjson
sha256sum Solution.ndjson
con-ron --verified --jobs=3 Solution.ndjson
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
cat >"$cfg" <<'JSON'
{
  "export_file_path": "Solution.ndjson",
  "num_threads": 3,
  "nat_extension": true,
  "string_extension": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true
}
JSON
nanoda_bin "$cfg"
echo 'Both independent checkers accepted the exported solution.'
