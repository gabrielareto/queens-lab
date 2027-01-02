"""Independent exact checks on the per-piece data. Does not call the solver.
For the log proof use a power polynomial G with a checked derivative residual
P G' - P'. See TRANSFER.md. No floating point arithmetic in acceptance tests.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, lcm
import sys
if not __debug__:
    raise RuntimeError("run with assertions enabled")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(100000)
root = Path(__file__).resolve().parent
raw = (root.parent/'data/alpha129.txt').read_bytes()
assert sha256(raw).hexdigest() == "f7976ea6385387be7f8b5f9dc77a867c0c66baa782622ea7d5bf3e5832566188"
header, *rows = [list(map(int, row.split())) for row in raw.splitlines()]
D, blocks = header
assert D == 2**320 and blocks == 64 and len(rows) == 192
S = 2**528
unit = 10**144
terms = 182
assert 3**(2*terms+1) > 3*S
P = {name: [] for name in ('r','r2','p2','la','lh')}
for line in (root/'pieces.txt').read_text().splitlines():
    name,j,v = line.split()
    assert int(j) == len(P[name])
    P[name].append(int(v))
assert [len(x) for x in P.values()] == [128,128,256,64,128]
assert all(x>=0 for k in ('r2','p2') for x in P[k])

def log12(a,b):
    # 2 atanh(z), 0 <= z <= 1/3. State error <9/8 units.
    assert b<=a<=2*b
    z,d = a-b,a+b
    w,lo = S*z//d,0
    for j in range(terms):
        lo += 2*w//(2*j+1)
        w = (w*z*z)//(d*d)
    return lo,lo+4*terms+1

two = log12(2,1)
def anchored(a,b):
    e=0
    while a>2*b:
        b*=2
        e+=1
    while a<b:
        a*=2
        e-=1
    assert abs(e)<=3
    lo,hi=log12(a,b)
    lo+=e*two[int(e<0)]
    hi+=e*two[int(e>=0)]
    mid=(lo+hi)//2
    assert 0<=mid-lo and 0<=hi-mid and max(mid-lo,hi-mid)*10**143<=S
    return mid

def reverse(p):
    # Coefficients of P(1-x).
    return [(-1)**k*sum(a*comb(i,k) for i,a in enumerate(p) if i>=k)
            for k in range(len(p))]

L=lcm(*range(1,428))
weights=[L//k for k in range(1,428)]
def witness(p,v,slant):
    assert len(p)==54
    assert (p[0]-sum(map(abs,p[1:])))*6 >= D and sum(map(abs,p))<=6*D
    assert 10*sum(abs(a)*3**i for i,a in enumerate(p) if i) <= p[0]
    g=[anchored(p[0],D)]
    for k in range(1,427):
        b=k*p[k]*S if k<len(p) else 0
        b-=sum(p[j]*(k-j)*g[k-j] for j in range(1,min(len(p),k)))
        g.append(b//(k*p[0]))
    # Recompute the entire convolution, including the high-degree tail.
    diff=[0]*(len(p)+len(g)-2)
    for j,a in enumerate(p):
        for i,b in enumerate(g[1:],1):
            diff[i+j-1]+=a*i*b
        if j>0:
            diff[j-1]-=S*j*a
    assert sum(map(abs,diff))*10**144<=S*D
    c=g.copy()
    if slant:
        for i,a in enumerate(p):
            c[i]-=a*(S//D)
    assert sum(map(abs,c))<=10**10*S
    integral=sum(a*w for a,w in zip(c,weights))
    assert abs(integral*unit-v*S*L)*10**137 <= S*L*unit
    return integral

def logs_ok():
    # The reflected polynomial must pass separately.
    for i,p in enumerate(rows):
        slant=i>=64
        v=P['lh'][i-64] if slant else P['la'][i]
        a=witness(p,v,slant)
        b=witness(reverse(p),v,slant)
        assert abs(a-b)*10**137<=S*L
    print('384 independent log-piece checks passed, including both orientations')

def thresholds():
    A={name:Q(sum(xs),len(xs)*unit) for name,xs in P.items()}
    T={k:Q(v) for k,v in map(str.split,(root/'full.txt').read_text().splitlines())}
    eps=Q(2**70,S)
    for tag, key in [('r2','U'),('p2','V')]:
        assert 0 <= T[key]-eps-A[tag] < Q(1,unit)
    M=int((root.parent/'evidence/facts.txt').read_text().splitlines()[0].split()[1])
    err=Q(2,10**135)
    def fits(a,d=M):
        price=5-a['r']-Q(2,2**1024)+2*a['la']+4*a['lh']
        return (a['r2']+err<=Q(1,10**130) and 2*(a['p2']+err)<=Q(1,2*10**134)
                and Q(1000*d+641,10**131)<=price-7*err
                and price+7*err<=Q(1000*d+643,10**131))
    assert fits(A) and not fits(A,M+1)
    assert not fits(dict(A,r2=2*A['r2']))
    assert not fits(dict(A,p2=Q(1,10**134)))
    assert not fits(dict(A,la=A['la']+Q(1,10**128)))
    price=5-A['r']+2*A['la']+4*A['lh']
    assert T['dual_lower']<=price<=T['dual_upper']
    print('704 entries, moment consistency, price, thresholds and four negative controls passed')

if __name__=='__main__':
    thresholds()
    logs_ok()
