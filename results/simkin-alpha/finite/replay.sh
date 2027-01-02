#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for f in Foundation Base Lift Profile Lower Endpoints Entropy SimkinBound Price Approx RationalGrid AnyTolerance Audit Cert Transport; do
  echo "Checking $f"
  lean -j2 -o "$f.olean" "$f.lean"
done
