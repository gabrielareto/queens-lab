"""Recompute both unrestricted searches and compare exact centred sets. Python 3.10+."""
import csv
import os
import subprocess
import tempfile
from collections import Counter
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def point(field):
    x, y = field.split(',')
    return int(x), int(y)


def classify(n, maximum, P):
    rows, cols, sums, diffs = [set(a) for a in zip(*[(x,y,x+y,x-y) for x,y in P])]
    board = set(range(-((n-1)//2), n//2+1))
    require(rows <= board and cols <= board and len(P) == len(set(P)), P)
    attacks = int(min(map(len, (rows, cols, sums, diffs))) < len(P))
    uncovered = sum(x+y not in sums and x-y not in diffs for x in board-rows for y in board-cols)
    deficit = maximum - n*n + uncovered
    require(0 <= deficit <= 2, ('claimed maximum or deficit contradicted', n, P))
    return deficit, attacks


def board_orbit(n, P):
    s = 1 - n%2
    for flip_x, flip_y, swap in product((False, True), repeat=3):
        yield tuple(sorted(((s-x if flip_x else x, s-y if flip_y else y)[::-1 if swap else 1])
                           for x,y in P))


def verify(rows, hits, representatives):
    sides = {5: range(9,50), 6: range(13,50)}
    jobs = {(int(r['k']),int(r['n'])): r for r in rows}
    require(len(jobs)==len(rows) and set(jobs)=={(k,n) for k in sides for n in sides[k]}, 'range')
    levels = {pair: [set(),set(),set()] for pair in jobs}
    attacks = Counter()
    for line in hits.splitlines():
        q, side, gap, flag, *fields = line.split()
        k, n, j, a = map(int,(q,side,gap,flag))
        P = tuple(sorted(map(point,fields)))
        require(len(P)==k and (j,a)==classify(n,int(jobs[k,n]['maximum']),P), line)
        require(P not in levels[k,n][j], ('duplicate',line))
        levels[k,n][j].add(P)
        attacks[k,n,j] += a
    expanded = {pair: set() for pair in jobs}
    for line in representatives.splitlines():
        q, side, *fields = line.split()
        k, n = int(q), int(side)
        expanded[k,n].update(board_orbit(n,tuple(map(point,fields))))
    total = 0
    for k in sides:
        common = None
        for n in reversed(sides[k]):
            row, bands = jobs[k,n], levels[k,n]
            all_hits = set.union(*bands)
            total += len(all_hits)
            require(all_hits == expanded[k,n], ('different families', k, n))
            require(len(bands[0]) > attacks[k,n,0], ('no independent optimum', k, n))
            common = bands[0] if common is None else common & bands[0]
            require(len(common)==int(row['common']), ('persistent', k, n))
            radius = max(abs(v) for P in all_hits for q in P for v in q)
            require(radius==int(row['radius']) and (n<48 or radius<=5), ('radius', k, n))
            for j, group in enumerate(bands):
                require(len(group)==int(row['count'+str(j)]), ('size',k,n,j))
                require(attacks[k,n,j]==int(row['attacks'+str(j)]), ('attacks',k,n,j))
                if n<=47:
                    same = group==levels[k,n+2][j]
                    require(int(same)==int(row['same'+str(j)]), ('stability',k,n,j))
    from check_dilates import P, Q, R, orbit
    original = ((-10,10), (-1,0), (0,-2), (1,1), (2,-1), (3,2))
    require(levels[6,21][0] == orbit(original) | orbit(R), 'two distinct corner orbits')
    require(levels[5,17][0] == orbit(P)|orbit(Q)|orbit(P,3)|orbit(Q,3), 'dilates')
    for k, start, winner in [(5,12,P),(6,22,P+((4,-3),))]:
        require(all(winner in levels[k,n][0] for n in range(start,50)), 'consecutive sizes')
    print(f'{len(rows)} boards, {total} placements. Exact families, scores and CSV statistics agree.')


def main():
    with (HERE/'second_check.csv').open() as source:
        rows = list(csv.DictReader(source))
    request = ''.join(f"{r['k']} {r['n']} {int(r['maximum'])-2}\n" for r in rows)
    with tempfile.TemporaryDirectory() as work:
        def compile_one(name):
            exe = Path(work)/name
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native','-std=c++17',
                            str(HERE/(name+'.cpp')), '-o', str(exe)],check=True)
            return exe
        fixed = compile_one('second_check')
        ranked = compile_one('symmetric_check')
        hits = subprocess.check_output([fixed,'--sets'], text=True)
        representatives = subprocess.check_output([ranked], input=request, text=True)
        verify(rows, hits, representatives)


if __name__ == '__main__':
    main()
