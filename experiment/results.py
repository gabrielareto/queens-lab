"""Recompute the reported medians and check all stored count vectors."""
from collections import defaultdict, Counter
from csv import DictReader
from statistics import median
import sys
if not __debug__:raise SystemExit("enable assertions")
ref={}
for path in ['impar11.csv','impar13.csv','direct.csv']+sys.argv[1:]:
    with open(path) as file:
        rows=list(DictReader(file))
    groups=defaultdict(list)
    for r in rows:
        n=int(r['n'])
        board=r['board']
        assert board in ('full','corner')
        q=tuple(map(int,r['Q'].split()))
        assert len(q)==n+1 and q[:2]==(1,n*n-int(board=='corner')) and min(q)>=0
        assert ref.setdefault((n,board),q)==q,(path,n,board)
        groups[n,board,r['variant']].append(r)
    if path=='direct.csv' or path in sys.argv[1:]:
        limit=13 if path=='direct.csv' else max(int(r['n']) for r in rows)
        assert limit in (9,13)
        want=Counter()
        for n in range(1,limit+1):
            for board in ('full','corner'):
                for variant in ['direct','signed']+(['plain'] if n<=10 else []):
                    want[n,board,variant]=3 if n>=11 and board=='full' else 1
        assert want==Counter({k:len(v) for k,v in groups.items()})
    if path.startswith('impar'):
        n=13 if path=='impar13.csv' else 11
        for variant in ('inverse','whole'):
            assert len(groups[n,'full',variant])==(2 if n==13 else 4)
    for (n,board,variant),batch in groups.items():
        if n<11 or board!='full':continue
        wall=median(float(r['elapsed_s']) for r in batch)
        mem=median(int(r['rss_KiB']) for r in batch)/1024
        print(f'{path} n={n} {variant:9s} ({len(batch)}) {wall:8.4f} s  {mem:8.2f} MiB')
print('Matched all available vectors for',len(ref),'boards.')
