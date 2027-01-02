#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for f in Foundation Base Lift Profile Lower Endpoints Entropy SimkinBound Price Approx RationalGrid AnyTolerance Audit Cert Transport \
  Board Target MatrixFix DiagFix Comparison Reduction RationalBoard LogSeries Factor Table129 Sampling Value Profile129 Fold Check129 DgTight RgControl \
  Totals129 RuleData Rule MomentError RuleNodes GridBatch/*.lean Rules129 Quadrature \
  Local Window Continuity Fiber Three SumPower InnerSum Paired PriceFold Panel \
  LocalTransfer Pieces129 Lines Compression Compact129 LogIndex LogContact LogModel Handoff129 Guards129; do
  f=${f%.lean}
  echo "Checking $f"
  lean -j1 -o "$f.olean" "$f.lean"
done
