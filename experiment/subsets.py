from itertools import combinations
from pathlib import Path
from random import Random
import subprocess, sys, tempfile
if not __debug__: raise SystemExit("enable assertions")
# At n<=4, even all 2^16 subsets fit within a single 20-bit digit.
R=Random(88222)
wd=Path(sys.argv[1]).resolve()
scratch = tempfile.TemporaryDirectory()
boardfile = Path(scratch.name)/'board.txt'
def independent(n,avail):
    v=[(i,j, i-j, i+j) for i in range(n) for j in range(n) if avail>>(i*n+j)&1]
    q=[0]*(n+1)
    def recurse(v,k):
        q[k]+=1
        for t,x in enumerate(v):
            recurse([y for y in v[t+1:] if all(a!=b for a,b in zip(x,y))],k+1)
    recurse(v,0)
    return q
def asrows(n,avail):
    return ''.join(''.join('.' if avail>>(i*n+j)&1 else '#' for j in range(n))+'\n' for i in range(n))
def check(n,boards,options=[[]],direct=False):
    data=''.join(f'{n} 0\n'+asrows(n,b) for b in boards)
    if n<=4:
        legal=[0]*(1<<(n*n))
        for k in range(n+1):
            for v in combinations(range(n*n),k):
                if all(len({f(i//n,i%n) for i in v})==k for f in [lambda x,y:x,lambda x,y:y,lambda x,y:x-y,lambda x,y:x+y]):
                    legal[sum(1<<i for i in v)] = 1<<(20*k)
        for i in range(n*n):
            m=1<<i
            for b in range(1<<(n*n)):
                if b&m: legal[b]+=legal[b^m]
        expect=[[n,0,*[(legal[b]>>(20*k))%2**20 for k in range(n+1)]] for b in boards]
    else: expect=[[n,0,*independent(n,b)] for b in boards]
    for opt in options:
        out=subprocess.check_output([wd/'centro','--batch',*opt],input=data,text=True)
        results=[list(map(int,l.split())) for l in out.splitlines()]
        assert len(results)==len(boards)
        for i,(r,e) in enumerate(zip(results,expect)):
            assert r==e,(n,i,boards[i],r,e)
    if direct:
        for i,(b,e) in enumerate(zip(boards,expect)):
            boardfile.write_text(asrows(n,b))
            for opts in [[],['--plain']]:
                r=list(map(int,subprocess.check_output([wd/'direct',str(n),boardfile,*opts],text=True).split()))
                assert r==e,(n,i,boards[i],r,e)
    print(n,len(boards), options,direct,'ok',flush=True)
for n in range(1,5):
    check(n,range(1<<(n*n)))
for n in range(5,14):
    boards=[]
    for f in range(4 if n<=9 else 1):
        for kind in range(3):
            b=0
            for z in range(14):
                i,j=R.randrange(n),R.randrange(n)
                b|=1<<(n*i+j)
                if kind==1:b|=1<<(n*(n-1-i)+j)
                if kind==2:b|=1<<(n*i+(n-1-j))
            boards.append(b)
    check(n,boards,options=[[],['--two'],['--check-last'],['--full-layer']],direct=True)
scratch.cleanup()
