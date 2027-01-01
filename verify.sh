#!/usr/bin/env bash
# From the project root after "lake exe cache get". Linux, Bash and Python 3.
# PREPARED_LEAN=1 can instead supply PATH and LEAN_PATH for the locked dependencies.
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ ${PREPARED_LEAN:-0} != 1 ]]; then
  deps=$(lake env printenv LEAN_PATH)
  export PATH="$(lake env printenv PATH)"
else
  deps=${LEAN_PATH:?Supply the locked dependencies}
fi
work=$(mktemp -d)
if [[ ${KEEP:-0} == 1 ]]; then echo "Build at $work"; else trap 'rm -rf "$work"' EXIT; fi
cp -R OddQueens *.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$deps" LEAN_NUM_THREADS=2
ulimit -s 131072 || true
lean --version | grep -F 'version 4.37.1'
if find . -name '*.olean' | grep -q .; then exit 2; fi
if grep -RnwE 'sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|implemented_by|unsafe|trustCompiler' --include='*.lean' --exclude=Challenge.lean .; then exit 3; fi
lean -j2 -DElab.async=false -s65536 -o Challenge.olean Challenge.lean
while read -r m; do
  echo "Elaborating $m"
  lean -j2 -DElab.async=false -s65536 -o "$m.olean" "$m.lean"
done < "$base/order.txt"
lean -j2 -DElab.async=false -s65536 -o Solution.olean Solution.lean
for m in Example Inspect Axioms Readback Checks; do
  echo "Executing $m"
  lean -j1 -DElab.async=false -s65536 "$m.lean" | tee "$m.log"
done
python3 -B - <<'PY'
from pathlib import Path
import re
for k in ['Axioms','Readback','Checks']:
    s=Path(k+'.log').read_text()
    names=re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]",s,re.M)
    assert len(names)==Path(k+'.lean').read_text().count('#print axioms')>0,k
    for m,axs in names:
        assert set(axs.split(', ')) <= {'propext','Classical.choice','Quot.sound'},(m,axs)
    if k=='Axioms':
        assert 'OddQueens.entry_bound' in dict(names)
        assert 'OddQueens.all_iff_remaining' in dict(names)
print('Axiom lists checked')
PY
if [[ ${REPLAY:-1} == 1 ]]; then
  leanchecker -v OddQueens
  leanchecker -v Solution
fi
echo 'Lean verification finished'
