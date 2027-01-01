"""Compare literal data in the independent computation, paper and Lean.
This is a transcription check. It does not interpret Lean or TeX."""
import re
import runpy
from pathlib import Path
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O")
import sys
if len(sys.argv)!=2:
    raise SystemExit("Pass the directory containing the pinned Lean checkout.")
root = Path(__file__).resolve().parent
lean = Path(sys.argv[1]) / 'OddQueens'
poly = (lean/'Polynomial.lean').read_text(encoding="utf-8")
data = (lean/'Data.lean').read_text(encoding="utf-8")
tex = (root/'OddQueens.tex').read_text(encoding="utf-8")
r = runpy.run_path(str(root/'verify.py'))
def ints(s):
    return [int(x) for x in re.findall(r"-?\d+",s)]
def rows(s):
    return [ints(line) for line in re.findall("⟨([^⟩]+)⟩",s)]
def padded(v):
    assert len(v)<=7
    return v + [0]*(7-len(v))
v,b = [[ints(line) for line in block.strip().splitlines()] for block in
       re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}",tex,re.S)]
vlean = rows(poly.split('def V (')[1].split('def G (')[0])
blean = rows(data.split('def base :')[1].split('def inv :')[0])
assert vlean[1:]+vlean[:1] == r['V']
assert v == [padded(row) for row in r['V']]
assert [row+[0] for row in b] == blean == r['basis'][:9]
assert r['det']==1
for key in ('P','D','E','K'):
    assert rows(poly.split('def '+key+' : Jet := ')[1].splitlines()[0])==[r[key]]
S = int(data.split('def S : ℤ := ')[1].splitlines()[0])
shift = rows(data.split('def shift : Row := ')[1].splitlines()[0])[0]
assert [Fraction(x,S) for x in shift]==r['basis'][9]
assert r'd=(0,61632952116455/10^{14},0,0,0,0,0,0,0,1)' in tex
assert r['basis'][9]==[0,Fraction(61632952116455,10**14)]+[0]*7+[1]
print("Transcription checks passed for V, B and d. Lean P, D, E and K match the rational calculation.")
n = 5*10**28+1
assert 12584**7 <= n < 12585**7
assert isqrt(n)//10**9-200002 == 23604
sq100 = isqrt(n*10**4)
h = lambda s: Fraction(16600)+31*Fraction(s,100*10**12)
assert Fraction(2353181,100)<h(sq100)<h(sq100+1)<Fraction(2353182,100)
print("First admissible odd n gives 23531.81 < loss < 23531.82 and floor(sqrt(n)/10^9) - 200002 = 23604.")
