"""Reproduce the two independent code paths for the finite bases."""
import csv
from pathlib import Path
import tempfile
import subprocess
import sys
import os

here = Path(__file__).resolve().parent


def bound(k,n):
    return {1:4*n-3, 2:8*n-20, 3:12*n-43-n%2,
            4:16*n-72, 5:20*n-108+n%2}[k]


def check(cond, detail):
    if not cond:
        raise ValueError(detail)


def repeat():
    py = subprocess.check_output([sys.executable,'-B',str(here/'verifica_marcos.py')])
    check(py.decode().splitlines() == (here/'checked_bases.txt').read_text().splitlines(), 'Python replay')
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'pairs'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        str(here/'pair_check.cpp'),'-o',str(exe)],check=True)
        other = subprocess.check_output([str(exe)]).decode()
        check(other.splitlines() == (here/'pair_check.csv').read_text().splitlines(), 'C++ replay')


def check_records():
    from verifica_marcos import cubiertas_patron
    with (here/'pair_check.csv').open() as f:
        vals = {(int(k),int(n)):int(m) for k,n,m in list(csv.reader(f))[1:]}
    lines = (here/'checked_bases.txt').read_text().splitlines()[1:19]
    bases = {tuple(map(int, row.split()[:2])):int(row.split()[2]) for row in lines}
    expected = {(k,n) for k,a,b in [(2,15,16),(3,15,16),(4,11,16),(5,13,20)]
                for n in range(a,b+1)}
    check(set(bases)==expected, 'incomplete bases')
    for k,n in expected:
        check(vals[k,n] == bases[k,n] == bound(k,n), (k,n))
        if k>=4:
            check(cubiertas_patron(n,k)==bound(k,n), ('witness',k,n))
    for k,n in [(4,10),(5,12)]:
        check(vals[k,n]>bound(k,n), ('premature threshold',k,n))
    for k,start in [(2,17),(3,17),(4,17),(5,21)]:
        for n in (start,start+1):
            slack = lambda t: bound(k,t)-bound(k-1,t)-(3*t-3*k+1)
            check(slack(n)>=0 and slack(n+2)==slack(n)+2, ('border',k,n))
            check(bound(k,n)-bound(k,n-2)==8*k, ('frame',k,n))
    for k,offset in ((4,4),(5,5)):
        for n in range(offset,101):
            m = bound(k,n) if n >= {4:11,5:13}[k] else vals[k,n]
            if (k,n) in vals:
                check(vals[k,n] == m, (k,n))
            if n>22:
                check(m==cubiertas_patron(n,k), ('tail',k,n))
            if n==offset:
                entries=[]
            entries.append(f'{n} {m}')
        path=here/f'b37493{k}.txt'
        if '--export' in sys.argv:
            path.write_text('\n'.join(entries)+'\n')
        check(entries==path.read_text().splitlines(), path)
    print('Coverage: 18 bases agree, 2 premature thresholds rejected, both files checked.')


if __name__ == '__main__':
    if '--full' in sys.argv:
        repeat()
    check_records()
