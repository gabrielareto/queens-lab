"""Small direct lower bounds at the exceptional sizes. Python 3, no inputs.
ChatGPT, 29 December 2026. These witnesses alone give no upper bounds.
"""
from itertools import product

P = ((-2,-2), (-1,0), (0,2), (1,-1), (2,1))
Q = ((-2,-1), (-1,2), (0,0), (1,-2), (2,1))
R = ((-10,-10), (-2,3), (-1,0), (0,2), (1,-1), (2,1))


def orbit(points, multiplier=1):
    return {tuple(sorted(((a*x,b*y)[::-1 if swap else 1]) for x,y in points))
            for a,b in product((-multiplier,multiplier), repeat=2)
            for swap in (False,True)}


def rows(n, placement):
    m = (n-1)//2
    if n%2==0 or any(abs(c)>m for p in placement for c in p):
        raise ValueError('bad board')
    axes = range(-m,m+1)
    X,Y,S,D = [set(a) for a in zip(*[(x,y,x+y,x-y) for x,y in placement])]
    if any(len(a)!=len(placement) for a in (X,Y,S,D)):
        raise ValueError('conflict')
    return [sum(x in X or y in Y or x+y in S or x-y in D for y in axes) for x in axes]


if __name__ == '__main__':
    A,B,C,D = orbit(P),orbit(Q),orbit(P,3),orbit(Q,3)
    if list(map(len,(A,B,C,D)))!=[8,2,8,2] or len(A|B|C|D)!=20:
        raise ValueError('five-queen orbit counts')
    for n,usual,dilated in [(15,193,193),(17,233,233),(19,273,257)]:
        for f,expected in [(A|B,usual),(C|D,dilated)]:
            if {sum(rows(n,p)) for p in f}!={expected}:
                raise ValueError(('five-queen score', n))
        print(f'Side {n}: ten originals cover {usual} each, ten dilates cover {dilated} each.')
    if sum(rows(21,R))!=347 or sum(rows(23,R))!=389:
        raise ValueError('corner score')
    print('Six queens: one corner example covers 347 on side 21 and 389 on side 23.')
