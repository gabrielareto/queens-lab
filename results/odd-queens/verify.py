#!/usr/bin/env python3
"""Independent exact check of the integer basis, geometry, algebra and bounds.
Python standard library only. Run without -O. No Lean output is read.
All displayed upper bounds are rational. Auxiliary board counts are tests.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O")

# Ascending polynomial order. Coordinates h,a,b,c,m,l,r,i,j,g.
P = [-27,-1698,3703,556,-1101,134,1]
D = [-3,-186,1345,2312,-2357,450,7]
E = [i*P[i] for i in range(1,len(P))]
K = [-1,-26,120,-46,1]
V = [[3,150,1169,788,-395,-154,7],[0,45,-1645,910,-702,277,-5],
     [-3,-204,-671,580,-1445,632,-9],[0,63,695,-578,-466,291,-5],
     [0,18,1998,-608,576,-418,2],[-3,-224,3147,-1960,995,-392,5],
     [-3,-256,443,1208,115,-392,5],[6,342,-464,-384,10,42],
     [-3,-168,403,-40,-197,-16,21],[0]]
basis = [[-6,32,22,-27,-69,-78,8,-10,80,0],
         [-21,40,27,-22,-27,-49,14,6,29,0],
         [8,10,-43,-22,87,49,46,26,32,0],
         [-13,45,21,58,13,-44,-46,-18,-31,0],
         [-64,32,52,7,-76,-65,-41,-10,-48,0],
         [42,0,39,0,5,-3,23,24,-37,0],
         [-1,0,1,0,0,1,1,-2,1,0],
         [0,-1,-1,0,0,0,1,1,0,0],
         [0,0,1,1,0,-1,0,-1,1,0],
         [0,F(61632952116455,10**14),0,0,0,0,0,0,0,1]]
center = [-722,766,1828,885,-1623,-1213,-1562,167,476]
half=F(1,2)

def cuts(n,u):
    h,a,b,c,m,l,r,i,j=u
    H,A,B,C=h+F(n,2),a+F(n,4),b+F(n,2),c+F(3*n,4)
    L,R=l-F(n,3)+half,r+F(n,3)+half
    I,J,Q=H-B-i+half,H-B+j+half,m+half+i+j
    S=n-h-3*a+2*b-3*c+3*m-2*l-2*r
    return (H,A,B,C,S,L,I,J,Q,R)

def continuous4(n,u):
    # Four times the two band counts with floor corrections omitted.
    H,A,B,C,S,L,I,J,Q,R=cuts(n,u)
    def tri(t): return 2*t*(t+1)
    w1=4*A*H-tri(H-R)-tri(A+Q-1)+tri(A+J-1)-tri(A+I-1)
    w2=tri(S-B)-tri(S-C)-(S-2*B-L+1)**2
    b1=(tri(B-H+Q-1)-tri(B-H+J-1)+tri(n-A-R)-tri(n-B-R)
        -(S+Q-2*H)**2-(S-2*A-R+1)**2)
    b2=4*(n-C)*(n-H+I-J+Q)-tri(n-C)-tri(n+L-H-1)
    return w1+w2,b1+b2

def reduced(n,u,color):
    return continuous4(n,u)[color]-F(7*n*n,12)-[1,-1][color]*F(n,6)-[1,half][color]

def unit(i,size):
    return [int(i==j) for j in range(size)]
def add(v,w):
    return [a+b for a,b in zip(v,w)]
def dot(v,w):
    return sum(a*b for a,b in zip(v,w))
def apply(M,x):
    return [dot(row,x) for row in M]

def recover(color):
    # Interpolate the symmetric matrix in 10 dimensions at g=1/2.
    H=[[F(0)]*10 for _ in range(10)]
    def f(u): return reduced(0,u,color)
    f0=f([0]*9)
    H[9][9]=4*f0
    for i in range(9):
        x=unit(i,9)
        plus,minus=f(x),f([-a for a in x])
        H[i][i]=(plus+minus-2*f0)/2
        H[i][9]=H[9][i]=(plus-minus)/2
    for i,j in combinations(range(9),2):
        x,y=unit(i,9),unit(j,9)
        H[i][j]=H[j][i]=(f(add(x,y))-f(x)-f(y)+f0)/2
    # Degree <=2 in (n,h,...,j), tested on a determining set.
    xs=[unit(i,10) for i in range(10)]
    for p in [[0]*10]+xs+[[-a for a in x] for x in xs]+[add(x,y) for x,y in combinations(xs,2)]:
        v=p[1:]+[half]
        assert reduced(p[0],p[1:],color)==dot(v,apply(H,v))
    return H

M=[recover(c) for c in range(2)]
def value(c,t): return sum(t**i*a for i,a in enumerate(c))
def bounds(c):
    return (sum(a*([lo,hi][a<0])**j for j,a in enumerate(c)),
            sum(a*([hi,lo][a<0])**j for j,a in enumerate(c)))
def absmax(pair): return max(map(abs,pair))
def poladd(x,y):
    return add(x+[0]*(max(len(x),len(y))-len(x)), y+[0]*(max(len(x),len(y))-len(y)))
def scale(c,k): return [x*k for x in c]
def mul(x,y):
    r=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y): r[i+j]+=a*b
    return r
def multiple(c):
    c=list(c)
    while len(c)>=len(P):
        q=c[-1]
        for j,x in enumerate(reversed(P)): c[-1-j]-=q*x
        c.pop()
    assert not any(c)
def linear(v): # (v . gamma) times D
    c=[]
    for i,p in enumerate(V):
        c=poladd(c,scale(p,dot(v,[half*(a-b) for a,b in zip(M[0][i],M[1][i])])))
    return c

lo=F(668664678341511715832801637426826,10**32)
hi=lo+F(1,10**32)
assert value(P,lo)<0<value(P,hi)
assert lo>6 and all(sum(P[i]*comb(i,j)*6**(i-j) for i in range(j,7))>0 for j in range(1,7))
dmin,dmax=bounds(D)
emin,emax=bounds(E)
assert dmin>0 and emin>0
assert dmin/(12*hi**2*emax)>F(1,100)
assert dmax/(12*lo**2*emin)<F(149,1000)**2
for i,b in enumerate(center):
    assert absmax(bounds(poladd(scale(V[i],1000),scale(D,-b))))<half*dmin
for c,A in enumerate(M):
    sig=[1,-1][c]
    # v^T H v + 2(sigma*t^2+t) D E = 0 mod P for v=V.
    h=mul([0,2,2*sig],mul(D,E))
    for i,j in product(range(10),repeat=2):
        h=poladd(h,scale(mul(V[i],V[j]),A[i][j]))
    multiple(h)
    # Clear tD in gradient identity for both colors, including g.
    for i in range(10):
        row=[]
        for j in range(10): row=poladd(row,scale(V[j],2*A[i][j]))
        r=poladd([0]+row,mul([-2,-2*sig],linear(unit(i,10))))
        if i==9: r=poladd(r,mul([0,4,0,-4],K))
        multiple(r)
print("Geometry polynomials, largest root, scale and 20 derivatives checked")

# Rational elimination, independent of the supplied inverse.
mat=[[F(y) for y in row] for row in basis]
det=1
for i in range(10):
    k=next(j for j in range(i,10) if mat[j][i])
    mat[k],mat[i]=mat[i],mat[k]
    det*=mat[i][i]*(1 if k==i else -1)
    for j in range(i+1,10):
        mat[j]=add(mat[j],scale(mat[i],-mat[j][i]/mat[i][i]))
assert abs(det)==1
radius=max(sum(abs(row[j]) for row in basis) for j in range(9))/F(2)
assert radius<=145
thin=10**12*sum(absmax(bounds(linear(row))) for row in basis)/dmin
assert thin<=700
def ceil(x): return -(-x//1)
print("Determinant",det,"radius",radius,"linear bound in 1e-12 <=",ceil(thin*1000),"/ 1000")
for A in M:
    c=sum(abs(dot(a,apply(A,b))) if i!=j else max(0,-dot(a,apply(A,b)))
          for i,a in enumerate(basis) for j,b in enumerate(basis))
    c/=4   # each input direction is halved in the displacement
    assert c<=66400
    print("Quadratic coefficient sum <=",ceil(c*1000),"/ 1000")
assert (lo+1)/(2*lo)<F(115,200)
assert 2000*F(149,1000)*F(115,200)<172
assert F(172*700,4000)<=31
assert 66400==4*16600
x0=223600000000000
assert x0*x0<5*10**28 and 969*x0>=216600*10**12
print("Both colors meet the h bound. Entry threshold checked.")

# Once v lies within one unit of tau and v>=10^6, the total displacement
# in any normalized coordinate is bounded by 0.002 v.
assert 145+2+F(10**6+1,2000)<=F(2*10**6,1000)
assert x0//10-1>=10**6 and x0**2 >= 10000*(x0+1)
# Check every affine facet over the full tube by its vertices and rays.
def margins(n,v,eps):
    u=[F((a+e)*v,1000) for a,e in zip(center,eps)]
    H,A,B,C,S,L,I,J,Q,R=cuts(n,u)
    zone=[]
    for y,loz,hiz in [(H,49,51),(A,24,26),(B,49,51),(C,74,76),
                      (L,-35,-32),(R,32,35),(S,98,102)]:
        zone.extend([100*y-loz*n,hiz*n-100*y])
    return zone+[I-(S-2*B),H-B-I,J-(H-B),2*H-S-J,Q-(2*H-S),-Q]
for eps in product((-2,2),repeat=9):
    base=margins(10**10,10**6,eps)
    assert min(base)>0
    for later in (margins(10**10+1,10**6,eps),margins(10**10+10000,10**6+1,eps)):
        assert all(y>=x for x,y in zip(base,later))
print("20 window inequalities at 512 vertices and both unbounded rays checked.")

def block(a,f,b,c,s,t,l,r):
    # Direct lattice count by column: vertical length = max(0,min(U)-max(L)).
    # Break at affine intersections. No use of triangle or stripe formulas.
    lines=[(0,c),(-1,t),(1,r),(0,b),(-1,s),(1,l)]
    cuts={a,f}
    for (m,p),(k,q) in combinations(lines,2):
        if m!=k:
            z=(q-p)//(m-k)
            for x in (z,z+1):
                if a<x<f: cuts.add(x)
    def length(x):
        vals=[m*x+p for m,p in lines]
        return max(0,min(vals[:3])-max(vals[3:]))
    points=sorted(cuts)
    total=sum((y-x)*(length(x)+length(y-1)) for x,y in zip(points,points[1:]))
    assert total%2==0
    return total//2

def exact_board(n,u):
    z=cuts(n,u)
    assert all(x.denominator==1 for x in z)
    H,A,B,C,S,L,I,J,Q,R=map(int,z)
    assert 0<A<B<C<n and 0<H<n and 0<S<2*n and -n<L<I<J<Q<R<n
    assert S-2*B<=I<=H-B<J<=2*H-S<Q<=0
    w=sum(block(a,f,0,H,0,S,l,r) for a,f in [(0,A),(B,C)]
          for l,r in [(-n,L),(I,J),(Q,R)])
    b=sum(block(a,f,H,n,S,2*n,l,r) for a,f in [(A,B),(C,n)]
          for l,r in [(L,I),(J,Q),(R,n)])
    cw,cb=continuous4(n,u)
    bits=((S-2*B-L+1)%2,(S+Q-2*H)%2,(S-2*A-R+1)%2)
    assert 4*w==cw+bits[0] and 4*b==cb+sum(bits[1:])
    return bits

# Diagnostic samples around the tube axis; not a universal proof.
bits=set()
for k in range(6):
    n=5*10**28+2*k+1
    phase=[F(-n,2),F(-n,4),F(-n,2),F(-3*n,4),-half,F(n,3)-half,-F(n,3)-half,half,-half]
    v=10**12
    u0=[x+round(F(a*v,1000)-x) for a,x in zip(center,phase)]
    for eps in product((0,1), repeat=3):
        v1=list(u0)
        for i,j in zip([0,5,6],eps): v1[i]+=j
        bits.add(exact_board(n,v1))
assert len(bits)==8
print("48 direct counts of both armies. All eight floor correction patterns covered.")
