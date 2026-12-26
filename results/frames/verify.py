"""Finite tests of the geometric claims. No search over sets of queens."""
from itertools import product


def aligned(a, b):
    dx,dy = abs(a[0]-b[0]),abs(a[1]-b[1])
    return dx == 0 or dy == 0 or dx == dy


def check(n):
    cells = list(product(range(n),repeat=2))
    directions = ((1,0),(-1,0),(0,1),(0,-1))
    seen = 0
    for p in cells:
        r,c = p
        arms = (n-1-r,r,n-1-c,c)
        # Basis vectors for the longest arm and a transverse direction.
        a,b = directions[arms.index(max(arms))]
        u,v = -b,a
        shadow = {q for q in cells if aligned(p,q)}
        twice_r = max(abs(2*r+1-n),abs(2*c+1-n))
        if len(shadow) != 4*n-3-twice_r:
            raise ValueError(('single score',n,p))
        # A given column always produces the same third crossing.
        # Test the images of both disjoint families of column crossings and the row family.
        targets = {}
        for q in cells:
            if q in shadow:
                continue
            dr,dc = q[0]-r,q[1]-c
            x,y = dr*a+dc*b,dr*u+dc*v
            points = [(x,0),(0,y),(abs(y),y)]
            for family,(i,j) in enumerate(points):
                z = (r+i*a+j*u,c+i*b+j*v)
                label = (family,x if family==0 else y)
                if z not in shadow or not aligned(q,z) or targets.setdefault(z,label)!=label:
                    raise ValueError(('crossings',n,p,q,z))
            seen += 1
    return seen


if __name__ == '__main__':
    total = sum(check(n) for n in range(1,17))
    print(f'Frames: three disjoint crossings checked for {total} ordered nonattacking pairs, sides 1 to 16.')
