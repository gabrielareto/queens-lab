"""Audit the archived family lists and, with --full, rebuild the finite certificates."""
from pathlib import Path
from itertools import product, combinations
import argparse
import csv
import os
import subprocess
import sys
import tempfile

import covers

HERE = Path(__file__).resolve().parent
EXPECTED = [
    (2,9,10,2,8,16,16,10,14,14,15,14),
    (3,8,12,2,10,8,32,8,20,34,21,35),
    (4,10,15,3,11,10,8,6,26,60,25,60),
]
WITNESS = ((-2,0),(-1,2),(0,-1),(1,1))


def need(ok, detail):
    if not ok:
        raise ValueError(detail)


def rows(name):
    with (HERE/name).open(newline='',encoding='ascii') as f:
        rd = csv.reader(f)
        next(rd)
        return list(rd)


def attack(x,y):
    i,j = abs(x[0]-y[0]),abs(x[1]-y[1])
    return not i or not j or i==j


def score(n,C):
    I = range(-((n-1)//2),n//2+1)
    need(all(a in I and b in I for a,b in C), ('outside board',n,C))
    return sum(any(attack(x,y) for y in C) for x in product(I,repeat=2))


def isolation():
    # Test the constructive proof at, just below and just above a capacity jump.
    for q in (2,3,4,5,6,7,8,13,14,43,44,50,57,58):
        b = 2
        while 1+(b-1)*(b-2)<q:
            b += 1
        need(b == 1+(covers.isqrt(4*q-4)+3)//2, ('rounding',q))
        if q==2:
            C = [(-1,-1),(0,1)]
        else:
            I = list(range(-((b-1)//2),b//2+1))
            corner = (I[0],I[0])
            free = [(x,y) for x,y in product(I,I) if not attack((x,y),corner)]
            C = [corner]+[next(p for p in free if p[0]==x) for x in I[1:]]
            C += [p for p in free if p not in C][:q-b]
        need(len(set(C))==q and all(not attack(C[0],p) for p in C[1:]), ('corner',q))
        need(score(b,C)==b*b, ('full board',q))
        if q==50:
            need(b==9, '50 queens')


def audit():
    need([tuple(map(int,r)) for r in rows('thresholds.csv')]==EXPECTED,'threshold summary')
    data = [list(map(int,r)) for r in rows('boards.csv')]
    boards = {(q,n):tuple(row) for q,n,*row in data}
    grid = {(k,n) for k,start,end in [(1,1,2),(2,2,15),(3,2,21),(4,2,26)]
            for n in range(start,end+1)}
    need(set(boards)==grid and len(data)==len(grid), 'board grid')
    families = {(q,p):set() for q in range(1,5) for p in (0,1)}
    for q,p,record in rows('stable.csv'):
        points=tuple(tuple(map(int,x[1:-1].split(','))) for x in record.split())
        key=int(q),int(p)
        need(len(points)==int(q) and points==tuple(sorted(set(points))),key)
        need(not any(attack(x,y) for x,y in combinations(points,2)), ('attack',key))
        need(points not in families[key], ('duplicate',key))
        families[key].add(points)
    previous = {0:(0,0),1:(0,0)}
    for q in range(1,5):
        for p in (0,1):
            ns = sorted(n for k,n in boards if k==q and n%2==p)
            b = min(n for n in ns if boards[q,n][-1])
            loss,value,size,bad,_ = boards[q,b]
            need(b>=previous[p][0] and b+1+previous[p][1]>loss, ('strict bound',q,b))
            need(not bad and len(families[q,p])==size, ('base family',q,b))
            for C in families[q,p]:
                need(all(covers.scan_loss(n,C)==loss
                         for n in (b,3*b-2)), ('loss test',q,b,C))
            previous[p] = b,loss
            if q>1:
                result = EXPECTED[q-2]
                need((b,loss)==result[8+2*p:10+2*p], ('base',q,p))
                need(size==result[5+p], ('family size',q,p))
        if q==1:
            continue
        _,a,b,c,d,_,_,count,*_ = EXPECTED[q-2]
        common = families[q,0] & families[q,1]
        need(len(common)==count, ('intersection',q))
        need(max(n for k,n in boards if k==q and boards[k,n][3])==a-1, ('attacks',q))
        need(boards[q,b-1][2]!=boards[q,b+1][2], ('last family change',q))
        need(all(score(d-1,C)<boards[q,d-1][1] for C in common), ('too early',q))
        need(all(score(n,C)==boards[q,n][1] for C in common for k,n in boards if k==q and n>=d),
             ('consecutive',q))
    for (q,n),(loss,value,size,bad,cert) in boards.items():
        need(value==q*(4*n-3)-loss and 0<=bad<=size and cert in (0,1), ('board',q,n))
    # Closed neighbourhood loss differs from attack-only loss at occupied attacked cells.
    C = ((0,0),(0,1))
    X = list(product(range(2),repeat=2))
    hits = {x:sum(attack(x,y) and x!=y for y in C) for x in X}
    internal = sum(max(0,m-1) for m in hits.values())
    radial = sum(max(abs(2*i-1),abs(2*j-1)) for i,j in C)
    extra = sum(hits[x]>0 for x in C)
    need((internal,radial,extra)==(2,2,2) and 10-score(2,C)==internal+radial+extra,
         'attacked occupied cells')
    need(boards[2,8][3]==4 and score(8,C)==44 and score(8,((-1,-1),(0,1)))==44,
         'attacking tie at 8')
    shared = families[4,0] & families[4,1]
    need(WITNESS in shared and {score(10,C) for C in shared}=={88}, 'four-queen witness')
    need(boards[4,10][1]==92 and boards[4,11][1]==104, 'four-queen transition')
    # A witness written in the other even-board convention cannot simply be held fixed.
    other = ((-2,-1),(-1,1),(0,-2),(1,0))
    need(score(12,other)==118 and score(12,WITNESS)==120,'coordinate convention')
    isolation()
    print('Thresholds: 61 board records and eight limiting families checked. N4con(4) = 11.')


def replay():
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp)/'direct'
        out = Path(temp)/'families.txt'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        str(HERE/'direct.cpp'),'-o',str(exe)],check=True)
        with out.open('wb') as f:
            subprocess.run([str(exe)],stdout=f,check=True)
        subprocess.run([sys.executable,'-B',str(HERE/'covers.py'),'--direct',str(out)],check=True)
        subprocess.run([sys.executable,'-B',str(HERE/'check_parity.py')],check=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    args = parser.parse_args()
    audit()
    if args.full:
        replay()
