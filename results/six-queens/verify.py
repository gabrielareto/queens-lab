"""Reproduce the finite search, check witnesses and compare exact optimizer sets."""
from itertools import product
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORNER=((-1,0),(1,1),(2,-1),(0,-2),(3,2),(-10,10))
COMMON=((-2,2),(-1,0),(0,-2),(1,1),(2,-1),(4,3))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def parse(fields):
    return tuple(sorted(tuple(map(int,p.split(','))) for p in fields))


def axes(P):
    return [set(a) for a in zip(*[(x,y,x+y,x-y) for x,y in P])]


def score(n,P):
    """Count by free rows and columns, independently of the C++ union masks."""
    z=set(range(-((n-1)//2),n//2+1))
    X,Y,S,D=axes(P)
    require(len(P)==6 and len(set(P))==6 and X<=z and Y<=z, ('invalid',n,P))
    return n*n-sum(x+y not in S and x-y not in D for x in z-X for y in z-Y)


def orbit(n,P):
    # For even n the centre of the paper's grid is (1/2,1/2).
    s=1-n%2
    for a,b,w in product([False,True],repeat=3):
        yield tuple(sorted(((s-x if a else x,s-y if b else y)[::-1 if w else 1])
                           for x,y in P))


def replay():
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'six'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        str(HERE/'six.cpp'),'-o',str(exe)],check=True)
        observed=subprocess.check_output([str(exe)]).decode()
        expected=(HERE/'prefix.txt').read_text()+(HERE/'full.txt').read_text()
        require(observed.splitlines()==expected.splitlines(), 'finite search transcript mismatch')


def check():
    prefix={}
    for line in (HERE/'prefix.txt').read_text().splitlines():
        n,b,*terms=line.split()
        P=parse(terms)
        require(all(len(s)==6 for s in axes(P)) and score(int(n),P)==int(b), line)
        prefix[int(n)]=int(b)
    require(sorted(prefix)==list(range(6,21)), 'prefix sizes')
    data=iter((HERE/'full.txt').read_text().splitlines())
    families={}
    for n in range(21,48):
        m,target,nodes,hits=map(int,next(data).split())
        require(n==m and nodes>0 and hits>0 and target==24*n-158+(n==21), n)
        family=set()
        for _ in range(hits):
            tag,*terms=next(data).split()
            require(tag=='positions',tag)
            family.update(orbit(n,parse(terms)))
        for P in family:
            require(all(len(s)==6 for s in axes(P)), ('attack',n,P))
            require(score(n,P)==target, ('coverage',n,P))
            if n>21:
                require(max(abs(v) for p in P for v in p)<=4, ('radius',n,P))
        require(len(family)==(16 if n==21 else 32), ('size',n))
        families[n]=family
        if n>=24:
            require(family==families[n-2], ('parity stabilization',n))
    require(next(data,None) is None, 'trailing data')
    require(tuple(sorted(CORNER)) in families[21] and score(21,CORNER)==347, 'corner witness')
    require({score(23,P) for P in families[21]}=={389}, 'transient family')
    require(not families[21]&families[22] and not families[21]&families[23], 'transition')
    common=families[22]&families[23]
    require(len(common)==16 and tuple(sorted(COMMON)) in common, 'persistent family')
    # Strict slopes at the first side of each parity for n>=48.
    for n in (48,49):
        B=[0,4*n-3,8*n-20,12*n-43-n%2,16*n-72,20*n-108+n%2,24*n-158]
        for j in range(2,7):
            require(B[j-1]+3*n-3<B[j], ('attacking bound',n,j))
        require(B[5]+3*n-17<B[6], ('edge bound',n))
    out=[f'{n} {prefix[n] if n<21 else 24*n-158+(n==21)}' for n in range(6,101)]
    path=HERE/'b374936.txt'
    if '--export' in sys.argv:
        path.write_text('\n'.join(out)+'\n')
    require(out==path.read_text().splitlines(), 'data file')
    print('Six queens: 347 on side 21. Optimizers: 16 at 21, 32 per parity from 22, 16 common.')
    print('All scores, symmetries, transitions, tail inequalities and the column through side 100 agree.')


if __name__=='__main__':
    if '--full' in sys.argv:
        replay()
    check()
