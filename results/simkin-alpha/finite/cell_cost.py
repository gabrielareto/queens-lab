"""Work count for the direct, full-degree *numerical* route. Optional Lean probe.
The probe checks a few exact sum-of-products vectors on precomputed factors.
It does not verify the factors or any bound in CellTests.
"""
from pathlib import Path
import subprocess, sys, tempfile, time
from audit_pieces import rows, blocks, S, D

root = Path(__file__).parent
table = [tuple(map(int, row.split())) for row in (root/'rule.txt').read_text().splitlines()]
X,Y = [[x for k,x,w in table if k==m] for m in (214,80)]
assert len(X)==214 and len(Y)==80 and all(0<x<S for x in X+Y)
U = 4*S*S
flags = [0,0]
for half in (0,1):
    for node in X:
        x = (node+half*S)*2*S
        cut = sorted([0,x,U-x,U])
        for a,b in zip(cut,cut[1:]):
            assert b>a and (b-a)%S==0
            for y0 in Y:
                y = a + ((b-a)//S)*y0
                assert a<y<b
                flags[int(x+y>=U)] += 1
m = blocks
nr = sum(flags)*m*m
np = sum(n*sum(2*m-i-up for i in range(2*m)) for up,n in enumerate(flags))
print(f'Full-degree bands with carry 0 and 1: {flags}',flush=True)
print(f'Row terms {nr}, sum-diagonal terms {np}, total {nr+np}',flush=True)
if sys.argv[1:] != ['--probe']:
    sys.exit(0)

def val(i,t):
    v = 0
    for a in reversed(rows[i]):
        v = (v*t)//U + a*(S//D)
    assert 0<v<=9*S
    return v

# First half, first band (so both carries are zero). Use 8 different outer nodes.
def example(node):
    x = node*2*S
    y = (x//S)*Y[0]
    assert 0<y<x and x+y<U
    s = [val(j,y) for j in range(m)]
    p = [val(m+j,x+y) for j in range(2*m)]
    f = [val(m+j,x-y) for j in range(m)]
    r = [val(m+j,U-x+y) for j in range(m)]
    v = f[::-1]+r
    out = [sum(s[j]*p[i+j]*(f[i-j] if i>=j else r[j-i-1])
               for j in range(m)) for i in range(m)]
    return f'example : window {m} {s} {p} {v} = {out} := by decide +kernel\n'

header = '''import Init
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def inner : List Nat → List Nat → List Nat → Nat
 | a::s, b::p, c::v => a*b*c + inner s p v
 | _, _, _ => 0
def window (m : Nat) (s p v : List Nat) : List Nat :=
  (List.range m).map (fun i => inner s (p.drop i) (v.drop (m-1-i)))
'''
samples = [example(x) for x in X[:8]]
with tempfile.TemporaryDirectory() as tmp:
    for n in (0,1,8):
        Path(tmp,'Probe.lean').write_text(header+''.join(samples[:n]))
        t = time.monotonic()
        subprocess.run(['lean','-j1','Probe.lean'],cwd=tmp,check=True,timeout=60)
        print(f'{n*m*m} terms in {n} vectors, wall including startup {time.monotonic()-t:.3f} s',flush=True)
