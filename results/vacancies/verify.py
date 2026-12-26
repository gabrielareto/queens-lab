"""Three low vacancy counts for six queens, plus fixed-size tests of insertion."""
import csv
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
from itertools import combinations, product
from pathlib import Path
from collections import Counter

HERE = Path(__file__).resolve().parent
SIX = HERE.parent / 'six-queens'
# This check is run as a script. Load the neighbouring verification functions by path.
import importlib.util
spec = importlib.util.spec_from_file_location('six_verification', SIX/'verify.py')
six = importlib.util.module_from_spec(spec)
spec.loader.exec_module(six)
require = six.require


def counts(nmax):
    path = HERE/'gf_q6.txt'
    record = json.loads((HERE.parent/'placements/checks/gf.json').read_text())['6']
    require(hashlib.sha256(path.read_bytes()).hexdigest() == record['digest'], 'GF source')
    p,d = [list(map(int, row.split())) for row in path.read_text().splitlines()]
    require(d[0] == 1 and [p[:16],d[:16]] == record['PD'], 'GF prefix')
    q = []
    for n in range(nmax+1):
        q.append((p[n] if n<len(p) else 0)-sum(d[j]*q[n-j] for j in range(1,min(n+1,len(d)))))
    archived = dict(tuple(map(int, l.split())) for l in
                    (HERE.parent/'placements/checks/archived_triangle.txt').read_text().splitlines())
    require(all(q[n] == archived[n*(n+1)//2+6] for n in range(6,16)), 'Q6 prefix')
    return q


def replay():
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'bands'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        str(SIX/'six.cpp'),'-o',str(exe)],check=True)
        out = subprocess.check_output([str(exe),'--bands']).decode()
        require(out.splitlines() == (HERE/'bands.txt').read_text().splitlines(), 'bands replay')


def bands():
    observed = {}
    data = iter((HERE/'bands.txt').read_text().splitlines())
    for n in range(21,36):
        side,low,nodes,hits = map(int,next(data).split())
        best = 24*n-158+(n==21)
        require(n == side and best-2 == low and nodes>0 and hits>0, ('header', n))
        classes = [set() for _ in range(3)]
        for _ in range(hits):
            tag,*record = next(data).split()
            require(tag == 'positions', tag)
            for P in six.orbit(n,six.parse(record)):
                require(all(len(s)==6 for s in six.axes(P)), ('attack',n,P))
                deficit = best-six.score(n,P)
                require(0<=deficit<=2, ('band',n,P))
                classes[deficit].add(P)
        observed[n] = classes
        if n>=24:
            require(all(abs(v)<=5 for f in classes for P in f for p in P for v in p), 'radius')
        if n>=26:
            require(classes==observed[n-2], ('exact sets',n))
        expected = {21:[16,32,0],22:[32,32,100],23:[32,16,80]}.get(n,[32,0,84-4*(n%2)])
        require(list(map(len,classes)) == expected, ('frequencies',n))
    require(next(data,None) is None, 'band transcript trailing data')
    for n in (36,37):
        require((24*n-158) - ((20*n-108+n%2)+3*n-17) > 2, 'edge gap')
    # Compare zero deficits against the separate search allowing attacks.
    full = iter((SIX/'full.txt').read_text().splitlines())
    for n in range(21,36):
        side,best,_,hits = map(int,next(full).split())
        family = {Q for _ in range(hits) for Q in six.orbit(n,six.parse(next(full).split()[1:]))}
        require(side == n and best == 24*n-158+(n==21) and family == observed[n][0], 'optima')
    q = counts(100)
    buf = io.StringIO()
    write = csv.writer(buf,lineterminator='\n').writerow
    write(['n','min_free','at_min','at_min_plus_one','at_min_plus_two','total_Q6'])
    for n in range(21,101):
        f = observed[n if n<36 else 34+n%2]
        write([n,n*n-24*n+158-(n==21),*map(len,f),q[n]])
    path = HERE/'frequencies.csv'
    if '--export' in sys.argv:
        path.write_text(buf.getvalue())
    require(path.read_text() == buf.getvalue(), 'frequencies')
    print('Six queens: frequencies 32, 0, 84 (even) or 32, 0, 80 (odd) from side 24.')


def compatible(a,b):
    x,y = abs(a[0]-b[0]),abs(a[1]-b[1])
    return x*y>0 and x!=y


def free(P,n):
    return {p for p in product(range(n),repeat=2) if all(compatible(p,q) for q in P)}


def terminal():
    # Exhaust only the 16 subsets of a 2 by 2 rectangle, in each of two shapes.
    for width in (1,2):
        corners = list(product((0,1),(0,width)))
        for mask in range(16):
            F = {p for i,p in enumerate(corners) if mask & (1<<i)}
            opposite = sum({a,b}<=F for a,b in [(corners[0],corners[3]),(corners[1],corners[2])])
            direct = sum(compatible(a,b) for a,b in combinations(F,2))
            require(direct == (width!=1)*opposite, (width,F))
    require(free([(0,1),(3,2)],4)=={(1,3),(2,0)}, 'non-square example')
    require(free([(0,0),(1,3)],4)=={(2,1),(3,2)}, 'square example')
    # Only the 120 unordered pairs of cells on the 4-board. No growing-depth search.
    census = Counter()
    for a,b in combinations(product(range(4),repeat=2),2):
        if not compatible(a,b):
            continue
        F = free([a,b],4)
        completions = sum(compatible(c,d) for c,d in combinations(F,2))
        census[len(F),completions]+=1
    require(census == {(1,0):24,(2,0):8,(2,1):4,(3,1):8}, '4-board census')
    require(sum(c*v for (u,c),v in census.items())==6*2, 'Q(4,4)')
    print('Insertion: all 32 local masks and Q(4,4) = 2 agree. Vacancy count alone loses geometry.')


if __name__ == '__main__':
    if '--full' in sys.argv:
        replay()
    bands()
    terminal()
