# Enumerate all independent subsets of the 6 x 6 board, comparing the parity
# rule with direct sums of distances on a grid of all relevant translations.
from itertools import combinations, permutations
if not __debug__:
    raise SystemExit('Run the parity checks without optimization.')
def score_shift(C,a,b,p):
    return sum(max(abs(2*(x-a)-p),abs(2*(y-b)-p)) for x,y in C)
def check(C):
    q=len(C)
    d=sorted(x-y for x,y in C)
    s=sorted(x+y for x,y in C)
    d0=d[q//2]
    s0=s[q//2]
    base=sum(abs(i-d0) for i in d)+sum(abs(i-s0) for i in s)
    scores=[{(a,b):score_shift(C,a,b,p) for a in range(-6,7) for b in range(-6,7)}
            for p in (0,1)]
    losses=[min(x.values()) for x in scores]
    A,B=[{x for x,v in t.items() if v==L} for t,L in zip(scores,losses)]
    if q%2:
        assert losses[(d0+s0)%2]==base and max(losses)==base+1
        assert A&B and (A if losses[0]<losses[1] else B)<=A&B
    else:
        assert A&B and losses==[base,base]
def independent(C):
    return len(set(y for x,y in C))==len(set(x-y for x,y in C))==len(set(x+y for x,y in C))==len(C)
for q in range(2,7):
    count=0
    for X in combinations(range(-2,4),q):
        for Y in permutations(range(-2,4),q):
            C=list(zip(X,Y))
            if independent(C): check(C);count+=1
    assert count == {2:340,3:1024,4:982,5:248,6:4}[q]
    print(q,count)
