"""Emit the five local arrays in the exact order used by the folded proof."""
from pathlib import Path
src = Path(__file__).parent
records = (src/'pieces.txt').read_text(encoding="ascii").splitlines()
sizes = {"r":128,"r2":128,"p2":256,"la":64,"lh":128}
rows = {k: [] for k in sizes}
for line in records:
    k,i,v = line.split()
    if str(len(rows[k])) != i or str(int(v)) != v:
        raise ValueError("noncanonical or unordered entry")
    rows[k].append(v)
if {k:len(v) for k,v in rows.items()} != sizes:
    raise ValueError("wrong table length")
s = '''import LocalTransfer

/-! Generated from pieces.txt by make_pieces.py. Kernel comparisons cover
the arrays and the full allowance for sample and quadrature errors. -/
namespace AlphaBoard.Pieces
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def saved : Data where
'''
for key,vals in rows.items():
    s += f'  {key} := [\n    ' + ',\n    '.join(vals) + ']\n'
s += '''
theorem saved_ready : Ready saved := by decide +kernel

theorem of_local_bounds (h : Fits saved) : Check :=
  check_iff_three.mpr (local_to_three saved saved_ready h)

theorem conditional_goal (h : Fits saved) : Rate129.Goal :=
  conditional_digits (of_local_bounds h)

end AlphaBoard.Pieces
#print axioms AlphaBoard.Pieces.saved_ready
#print axioms AlphaBoard.Pieces.of_local_bounds
#print axioms AlphaBoard.Pieces.conditional_goal
#check @AlphaBoard.Pieces.conditional_goal
'''
(src/'Pieces129.lean').write_text(s)
