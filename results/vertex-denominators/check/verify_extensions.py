#!/usr/bin/env python3
"""Independent finite audit of three constructions, Python 3.9+.

Coordinates in order from P0. Bill Parker, Counterexamples to the Fibonacci conjecture for
vertex denominators of nonattacking queens, v1.0.3 (2026-12-12), section 3,
Table 2 (lines 190-191) and Table 3 (lines 253-257). Question 2 in section 6.
https://github.com/Mind37/queens-vertex-denominators/blob/908bbcfe158210450c9df74a4e85bd8ad8b0e47b/paper/queens-denominators.md
Definitions from Seth Chaiken, Christopher R. H. Hanusa and Thomas Zaslavsky,
A q-Queens Problem IV. Attacking Configurations and Their Denominators,
arXiv:1807.04741v1 (2018), pp. 3-5, 17-18, sections 2 and 6.
https://arxiv.org/pdf/1807.04741v1
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

SEED9 = [(24,27),(0,23),(37,24),(24,37),(14,23),(14,37),(18,27),(18,5),(21,24)]
SEED10 = [(19,0),(19,26),(0,29),(0,19),(56,37),(8,29),(8,37),(5,26),(5,24),(12,19)]
SEED11 = [(0,82),(0,36),(70,34),(70,66),(27,55),(27,109),(36,34),(36,0),
       (38,36),(38,66),(19,55)]


def box(points):
    bounds = [(min(v), max(v)) for v in zip(*points)]
    return bounds, [hi - lo for lo, hi in bounds]


def extend(points, corner=-1):
    """Cross the long span. Extend outward at the short-span endpoint."""
    bounds, spans = box(points)
    p = list(points[corner])
    assert min(spans) > 0 and spans[0] != spans[1]
    assert all(t in b for t, b in zip(p, bounds))
    j = spans.index(max(spans))
    k = 1 - j
    p[j] = sum(bounds[j]) - p[j]
    p[k] += (-1 if p[k] == bounds[k][0] else 1) * spans[j]
    return points + [tuple(p)]


def separation(points):
    """Least squared distance in integral coordinates."""
    return min((x-u)**2 + (y-v)**2 for (x,y),(u,v) in combinations(points,2))


def rank(rows):
    """Exact row reduction over Q, using the first nonzero entry as pivot."""
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j not in basis:
                basis[j] = [x / a for x in v]
                break
            v = [x - a*y for x, y in zip(v, basis[j])]
    return len(basis)


def inspect(points):
    bounds, spans = box(points)
    d, m = max(spans), 2 * len(points)
    z = [Fraction(c - lo, d) for p in points for c, (lo, hi) in zip(p, bounds)]
    assert len(set(points)) == len(points) and all(0 <= t <= 1 for t in z)
    primitive = gcd(*(c - points[0][j] for p in points for j, c in enumerate(p)))
    denominator = lcm(*(t.denominator for t in z))
    attacks, facets = [], []
    for i, j in combinations(range(0, m, 2), 2):
        for a, b in ((1,0), (0,1), (1,-1), (1,1)):
            if a*(z[i]-z[j]) + b*(z[i+1]-z[j+1]) == 0:
                row = [0]*m
                row[i:i+2], row[j:j+2] = [a,b], [-a,-b]
                attacks.append(row)
    for i, t in enumerate(z):
        if t in (0,1):
            row = [0]*m
            row[i] = 1
            facets.append(row)
    return d, primitive, denominator, rank(attacks), rank(attacks + facets)


def obstruction(n, bound):
    """Factors p^e || n exceeding bound, by exhaustive trial division."""
    bad = []
    p = 2
    while p*p <= n:
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        if power > bound:
            bad.append(power)
        p += 1
    if n > bound:
        bad.append(n)
    return bad


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are checked.")
    print(__doc__)
    print("A appends (0,61) to the nine-queen seed. B appends (-82,0) to the eleven-queen seed.")
    print("C starts at P4=(56,37) in Parker's ten-queen seed, with no preliminary step.")
    print("Rank pairs give attack rank / rank with all incident facets.")
    assert SEED10[4] == (56,37) and box(SEED10)[1] == [56,37]
    assert extend(extend(SEED10,4))[-2:] == [(0,93),(-93,0)]
    first = SEED9 + [(0,61)]
    assert extend(first)[-1] == (-56,5)
    print(" q     F_q      A_q   ranks      B_q   ranks    prime powers missing from lcm(1,...,F_q)")
    f = [0,1]
    for q in range(2,33):
        f.append(f[-1] + f[-2])
    A, B, C = SEED9, SEED11, SEED10
    found = {}
    for q in range(9,33):
        if q >= 10:
            A = first if q == 10 else extend(A)
        if q >= 11:
            C = extend(C,4) if q == 11 else extend(C)
        if q >= 12:
            B = SEED11 + [(-82,0)] if q == 12 else extend(B)
        da = 37*f[q-8] + 19*f[q-9]
        db = 109*f[q-10] + 43*f[q-11] if q >= 11 else None
        if q >= 10:
            assert len(C) == q and inspect(C) == (da,1,da,2*q-3,2*q)
            assert sorted(box(C)[1]) == sorted(box(A)[1])
            assert (separation(A),separation(C)) == (18,4)
        assert db is None or db > da
        line, bad = f"{q:2} {f[q]:7}", []
        for name, points, expected in (("A",A,da), ("B",B,db)):
            if expected is None:
                line += "       -       -"
                continue
            d, g, den, r, s = inspect(points)
            assert len(points) == q and (d,g,den,r,s) == (expected,1,expected,2*q-3,2*q)
            assert f[q] < den < 2*f[q]
            line += f" {den:7}   {r:2}/{s:2}"
            bad.extend(f"{name}={v}" for v in obstruction(den, f[q]))
        if bad:
            found[q] = bad
        print(line, "  ", " ".join(bad) or "-")
    assert set(found) == {9,11,12,16,17,20,24,26,31}
    print("C adds (0,93) and then (-93,0). At every q from 10 through 32 its two spans,")
    print("ranks and denominator match A's. Its least squared distance is 4 versus 18 in A")
    print("in the integral model, distinguishing the configurations even after relabeling.")
    assert inspect(SEED9 + [(0,60)]) == (55,1,55,16,19)
    assert inspect([(2*x,2*y) for x,y in first]) == (112,2,56,17,20)
    assert not obstruction(56,55) and obstruction(1024,987) == [1024]
    print("Controls passed. (0,60) gives ranks 16/19. Doubling A at q=10 gives span 112")
    print("but denominator 56. This divides lcm(1,...,55), while 1024 does not divide lcm(1,...,987).")
    print("Every witness has distinct queens and normalizes to the closed cube.")
    print("Each witness has difference gcd 1 and least common denominator equal to its long span.")
    print("These finite checks give witnesses only. No optimality or period is inferred.")


if __name__ == "__main__":
    main()
