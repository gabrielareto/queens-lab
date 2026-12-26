"""Check the B21 witness only. Run with Python 3. No solver or search."""
from itertools import combinations
queens = [(-10,10), (-1,0), (0,-2), (1,1), (2,-1), (3,2)]
board = range(-10,11)


def same_line(x,y,a,b):
    return x==a or y==b or x+y==a+b or x-y==a-b


if len(queens)!=6 or not all(x in board and y in board for x,y in queens):
    raise ValueError('bad placement')
if any(same_line(*p,*q) for p,q in combinations(queens,2)):
    raise ValueError('attacking pair')
rows = [sum(any(same_line(x,y,*q) for q in queens) for y in board) for x in board]
print(rows)
print('covered:', sum(rows), 'free:', 441-sum(rows))
if sum(rows)!=347:
    raise ValueError('unexpected score')
