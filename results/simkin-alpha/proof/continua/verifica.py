"""Independent monomial integration for small continuous queens witnesses.
Python 3.10+ standard library, assertions enabled. All bounds are rational.
Input D,m, then m lines for A and 2m lines for H, local variables on [0,1].
"""
from pathlib import Path
from math import comb,lcm,floor,ceil
from fractions import Fraction as Q
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))

def read(file):
    header,*body=Path(file).read_text().splitlines()
    D,m=map(int,header.split())
    a=[[int(x) for x in line.split()] for line in body if line.strip()]
    assert D>0 and m>=1 and len(a)==3*m and all(a)
    k=max(map(len,a))
    return [p+[0]*(k-len(p)) for p in a],m,D,k-1

def uni(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return r

def at_half(p,w):
    # Numerator coefficients for p((w+x)/2) scaled by 2^deg p.
    n=len(p)-1
    if w==0:return [v<<(n-i) for i,v in enumerate(p)]
    out=[0]*(n+1)
    for i,x in enumerate(p):
        val=x<<(n-i)
        for j in range(i+1):out[j]+=val*comb(i,j)
    return out

def integral(p,D):
    L=lcm(*range(1,len(p)+1))
    return Q(sum(x*(L//(i+1)) for i,x in enumerate(p)),D*L)

def bound(poly,D,depth):
    # Exact power to Bernstein transformation. Bisection at 1/2 by de Casteljau.
    n=len(poly)-1
    B=[comb(n,k) for k in range(n+1)]
    W=lcm(*B)
    c=[x*(W//v) for x,v in zip(poly,B)]
    z=[0]*(n+1)
    for i,x in enumerate(c):
        if x:
            v=1
            for k in range(i,n+1):
                z[k]+=x*v
                v=v*(k+1)//(k+1-i)
    def sub(v,d):
        if d==0:return min(v),max(v)
        left=[];right=[]
        for j in range(n+1):
            left.append(v[0]<<(n-j))
            right.append(v[-1]<<(n-j))
            v=[a+b for a,b in zip(v,v[1:])]
        a,b=sub(left,d-1); e,f=sub(right[::-1],d-1)
        return min(a,e),max(b,f)
    lo,hi=sub(z,depth)
    divisor=(W*D)<<(n*depth)
    return Q(lo,divisor),Q(hi,divisor)

def times_affine(P,c,u,v):
    # multiply bivariate coefficient table by c+u*x+v*y
    T=[[0]*(len(P)+1-i) for i in range(len(P)+1)]
    for i,row in enumerate(P):
        for j,x in enumerate(row):
            T[i][j]+=c*x
            T[i+1][j]+=u*x
            T[i][j+1]+=v*x
    return T

def mixed(A,B,C,spec,other,b):
    # A(y) B((c+u*x+v*y)/b) C((k+r*x+s*y)/b), times b^(deg B+deg C)
    degree=len(A)-1
    Ab=[x*b**(degree-i) for i,x in enumerate(B)]
    P=[[Ab[-1]]]
    for x in Ab[-2::-1]:
        P=times_affine(P,*spec)
        P[0][0]+=x
    Q0=[x*b**(degree-i) for i,x in enumerate(C)]
    T=[[v*Q0[-1] for v in row] for row in P]
    for x in Q0[-2::-1]:
        T=times_affine(T,*other)
        for i,row in enumerate(P):
            for j,y in enumerate(row):T[i][j]+=x*y
    return [uni(row,A) for row in T]

def integrate_y(table,lo,hi,L,opp):
    # symbolic antiderivative evaluated at two of {0,1,x,1-x}.
    val=[0]*(len(table[0])+1)
    for label,sign in ((lo,-1),(hi,1)):
        if label=='0':continue
        for i,row in enumerate(table):
            for j,x in enumerate(row):
                t=x*(L//(j+1))*sign
                if label=='x':val[i+j+1]+=t
                elif label=='1':val[i]+=t
                else:
                    assert label=='s'
                    for k,g in enumerate(opp[j+1]):val[i+k]+=g*t
    return val


def defects(p,m,D,K,diag):
    # Choose the polynomial on each open triangle by one exact interior point.
    # x,y local coordinates. Lines y=x and y=1-x strip the cell into slices.
    b=2 if diag else 1
    N=b*m
    base=m if diag else 0
    start=0 if diag else m
    L=lcm(*range(1,3*K+2))
    denom=N*D**4*b**(2*K)*L
    opp=[[(-1)**k*comb(j,k) for k in range(j+1)] for j in range(3*K+2)]
    result=[]
    for i in range(N):
        cache={}
        for w in (0,1):
            x=2+4*w
            pts=sorted([(0,'0'),(x,'x'),(8-x,'s'),(8,'1')])
            v=[0]*(3*K+2)
            if diag:v[0]+=denom//D
            for j in range(N):
                for ((y0,lo),(y1,hi)) in zip(pts,pts[1:]):
                    y=(y0+y1)//2
                    s=8*(i+j)+x+y
                    t=8*(i-j)+x-y
                    if diag and s>8*N:continue
                    assert t and s%(8*b) and t%(8*b)
                    r=s//(8*b)
                    l=abs(t)//(8*b)
                    sign=1 if t>0 else -1
                    spec=(i+j-b*r,1,1)
                    other=((i-j)*sign-b*l,sign,-sign)
                    assert 0<=(8*spec[0]+x+y)<8*b
                    assert 0<=(8*other[0]+sign*(x-y))<8*b
                    assert max(l,r)<(m if diag else 2*m)
                    key=(j,r,l,spec,other)
                    if key not in cache:
                        cache[key]=mixed(p[base+j],p[start+r],p[start+l],spec,other,b)
                    val=integrate_y(cache[key],lo,hi,L,opp)
                    for k,u in enumerate(val):v[k]+=u
            z=uni(v,p[base+i])
            z[0]-=denom
            assert len(z)==4*K+2
            result.append(at_half(z,w))
    return result,denom<<(4*K+1)


