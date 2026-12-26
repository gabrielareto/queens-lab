"""Cross-check B21, without symmetry reduction. Python 3.10+, standard library."""
from itertools import product
from pathlib import Path
from verify import orbit, parse

cells = list(product(range(-10,11), repeat=2))
# Cast eight rays, including the queen once. A ray continues through other queens.
rays = []
for x,y in cells:
    reached = {(x,y)}
    for dx,dy in product([-1,0,1],repeat=2):
        if dx or dy:
            u,v = x+dx,y+dy
            while max(abs(u),abs(v))<=10:
                reached.add((u,v))
                u,v = u+dx,v+dy
    rays.append(sum(1 << ((u+10)*21+(v+10)) for u,v in reached))


def find(needed, available, covered, picked):
    if needed==0:
        if covered.bit_count()>=347:
            yield tuple(sorted(cells[i] for i in picked))
        return
    gap = 347-covered.bit_count()
    if needed==1:
        for i in available:
            if (rays[i] & ~covered).bit_count() >= gap:
                yield tuple(sorted(cells[j] for j in picked+(i,)))
        return
    # Ties are broken by smaller cell index here, unlike the C++ routine.
    ranks = sorted( (-(rays[i] & ~covered).bit_count(),i) for i in available )
    for a,(cost,i) in enumerate(ranks):
        if len(ranks)-a<needed or -needed*cost<gap:
            return
        tail = []
        for b in range(a+1,len(ranks)):
            other,j=ranks[b]
            if -other-(needed-1)*cost < gap:
                break
            tail.append(j)
        if len(tail)>=needed-1:
            yield from find(needed-1,tail,covered|rays[i],picked+(i,))


if __name__=='__main__':
    found=list(find(6,range(441),0,()))
    with (Path(__file__).parent/'full.txt').open() as source:
        count=int(next(source).split()[-1])
        target={Q for _ in range(count) for Q in orbit(21,parse(next(source).split()[1:]))}
    if set(found)!=target or len(found)!=16:
        raise ValueError('B21 all-placements comparison failed')
    print('B21: the 16 placements reaching 347 agree without using symmetry in the search.')
