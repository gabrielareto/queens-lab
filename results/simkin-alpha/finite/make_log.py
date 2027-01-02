from audit_pieces import rows, P, anchored, S, D, reverse, unit
from pathlib import Path
import sys
if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(1000000)
root=Path(__file__).parent
def coefficients(p,slant):
    g=[anchored(p[0],D)]
    for k in range(1,427):
        b=k*p[k]*S if k<len(p) else 0
        b-=sum(p[j]*(k-j)*g[k-j] for j in range(1,min(len(p),k)))
        g.append(b//(k*p[0]))
    while len(g)>55 and abs(g[-1])<10**8: g.pop()
    r=[0]*(len(p)+len(g)-2)
    for j,a in enumerate(p):
        for i,b in enumerate(g[1:],1):
            r[i+j-1]+=a*i*b
        if j>0:
            r[j-1]-=S*j*a
    assert sum(map(abs,r))*10**144<=S*D
    c=g.copy()
    if slant:
        for i,a in enumerate(p): c[i]-=a*(S//D)
    k=next(k for k in range(-3,3) if 16*D<=3*p[0]*(2**(k+3))<=32*D)
    return c,r,k

def pack(c):
    w=max(map(abs,c)).bit_length()+1
    z=sum((x+(1<<(w-1)))<<(w*i) for i,x in enumerate(c))
    return f'(decode {w} {len(c)} {z})'
def row(i):
    return rows[i], P['lh' if i>=64 else 'la'][i-64 if i>=64 else i], int(i>=64)
header='''import Bundle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
namespace PieceCert
'''
def cert(i,rev):
    a,v,d=row(i)
    p=reverse(a) if rev else a
    c,r,k=coefficients(p,d)
    return f'''private theorem witness{i:03d}_{int(rev)} : Evidence ({a}) ({v}) {d} {str(rev).lower()} := by
  refine ⟨{pack(p) if rev else str(a)}, {pack(c)}, {pack(r)}, ({k}), ?_⟩
  decide +kernel
'''
def group(lo,hi):
    s=header
    for i in range(lo,hi):
        s+=cert(i,False)+cert(i,True)
    proof='.nil'
    for i in reversed(range(lo,hi)):
        proof=f'(.cons witness{i:03d}_0 witness{i:03d}_1 {proof})'
    s+=f'theorem block{lo:03d} : Checked {row(lo)[2]} {rows[lo:hi]} {[row(i)[1] for i in range(lo,hi)]} :=\n  {proof}\nend PieceCert\n'
    return s
def combine(items):
    while len(items)>1:
        items=[f'(fuse {x} {items[i+1]})' if i+1<len(items) else x
               for i,x in enumerate(items) if i%2==0]
    return items[0]
if __name__=='__main__':
    dst=Path(sys.argv[1]) if len(sys.argv)>1 else root
    (dst/'LogBatch').mkdir(exist_ok=True,parents=True)
    bs=2
    for i in range(0,192,bs):
        (dst/'LogBatch'/f'B{i:03d}.lean').write_text(group(i,i+bs))
    s=''.join(f'import LogBatch.B{i:03d}\n' for i in range(0,192,bs))
    s+='''import Handoff129
namespace PieceCert
open AlphaBoard AlphaBoard.Pieces
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
'''
    for name,l,h,r,t in [('axis_checked',0,64,'axialData','la'),('slant_checked',64,192,'slantData','lh')]:
        proof=combine([f'block{i:03d}' for i in range(l,h,bs)])
        s+=f'theorem {name} : Checked {row(l)[2]} {r} saved.{t} := by\n  have w := {proof}\n  exact w\n#print axioms {name}\n'
    (dst/'LogTables.lean').write_text(s+'end PieceCert\n')
