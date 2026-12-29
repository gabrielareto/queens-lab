"""Audit the reported cutoffs directly from raw statistics. Run --full to repeat the two enumerations."""
from pathlib import Path
import csv
import subprocess
import sys

here = Path(__file__).resolve().parent

def require(test, field):
    if not test:
        raise ValueError(field)

def check():
    table = {}
    with (here/'second_check.csv').open() as f:
        for row in csv.DictReader(f):
            d = {k:int(v) if v else None for k,v in row.items()}
            key = d['k'],d['n']
            require(key not in table, key)
            table[key] = d
    require(len(table)==78,'cases')
    for k,start,linear,n1,n2,n4,gap,perm in [
            (5,9,13,[10,10,13],[18,18,18],12,15,2),
            (6,13,22,[14,14,15],[22,24,24],22,24,16)]:
        rows = {n:table[k,n] for n in range(start,50)}
        formula = lambda n: 20*n-108+n%2 if k==5 else 24*n-158
        for n,d in rows.items():
            require(d['count0']>d['attacks0'],(k,n,'attainment'))
            if n>=linear:
                require(d['maximum']==formula(n),(k,n,'score'))
            if n>=n2[2]:
                expect = ((10,0,48) if n%2 else (40,0,16)) if k==5 else (32,0,84-4*(n%2))
                require(tuple(d['count'+str(j)] for j in range(3))==expect,(k,n,'bands'))
            if n>=48:
                require(d['radius']<=5,(k,n,'transfer'))
            for b in (5,6):
                m=50+n%2
                current = 20*m-108+m%2 if b==5 else 24*m-158
                prior = 16*m-72 if b==5 else 20*m-108+m%2
                require(current-prior-max(3*m-3,3*m-3*b+1)>2,(b,m,'attack or edge'))
        require(rows[linear-1]['maximum']!=formula(linear-1),'least score tail')
        for t in range(3):
            require(1+max(n for n,d in rows.items() if any(d['attacks'+str(j)] for j in range(t+1)))==n1[t],'N1')
            require(1+max(n for n,d in rows.items() if n<=47 and not all(d['same'+str(j)] for j in range(t+1)))==n2[t],'N2')
            require(sum(rows[n2[t]-1]['count'+str(j)] for j in range(t+1)) !=
                    sum(rows[n2[t]+1]['count'+str(j)] for j in range(t+1)),'cumulative minimality')
        require(min(n for n,d in rows.items() if d['common'])==n4 and rows[n4]['common']==perm,'N4')
        require(1+max(n for n,d in rows.items() if d['count1'])==gap,'gap')
        require(all(rows[n]['count2'] for n in range(gap,50)),'second attainable')
    print('All 78 records, both tails and least cutoffs agree.')

if __name__ == '__main__':
    check()
    subprocess.run([sys.executable,'-B',str(here/'check_dilates.py')],check=True)
    if '--full' in sys.argv:
        subprocess.run([sys.executable,'-B',str(here/'compare_checks.py')],check=True)
