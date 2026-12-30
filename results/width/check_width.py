#!/usr/bin/env python3
"""Check Mikhailovskii widths on ordinary boards. Python 3.9+, standard library.

Run without -O. A permutation tuple holds the values at 1,...,n in that order.
We count distinct permutations, not orbits. The rank convention is a sensitivity
test only. It is not the formula in Definition 1.3 of arXiv:1805.07329v1.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import gcd


def legal(f):
    n = len(f)
    return (sorted(f) == list(range(1, n + 1))
            and len({v + i for i, v in enumerate(f)}) == n
            and len({v - i for i, v in enumerate(f)}) == n)


def solutions(n):
    """Exhaust positions from left to right with row and diagonal masks."""
    full = (1 << n) - 1

    def visit(rows, up, down, prefix):
        if rows == full:
            yield prefix
            return
        free = full & ~(rows | up | down)
        while free:
            bit = free & -free
            free ^= bit
            yield from visit(rows | bit, (up | bit) << 1, (down | bit) >> 1,
                             prefix + (bit.bit_length(),))

    yield from visit(0, 0, 0, ())


def inverse(f):
    inv = [0] * len(f)
    for i, v in enumerate(f, 1):
        inv[v - 1] = i
    return tuple(inv)


def images(f):
    """List all eight operations, even when some images coincide."""
    for h in (f, inverse(f)):
        for k in (h, h[::-1]):
            yield k
            yield tuple(len(f) + 1 - v for v in k)


def greedy(f, rank=False):
    """The endpoints of successive longest admissible prefixes (one-based)."""
    n = len(f)
    ends = [0]
    for i in range(2, n):
        if i - ends[-1] < 2:
            continue
        bad_pair = not rank and n % 2 and (f[i] - f[i - 2]) % 2
        bad_triple = (i - ends[-1] >= 4
                      and (f[i] - 2*f[i - 2] + f[i - 4]) % (n + 1))
        if bad_pair or bad_triple:
            ends.append(i)
    return tuple(ends[1:] + [n])


@lru_cache(None)
def tables(n, rank):
    """Enumerate parameter pairs directly on each step-two index interval."""
    data = {}
    for start in range(n + 1):
        for stop in range(start, n + 1):
            xs = [i // 2 + 1 if rank else i + 1 for i in range(start, stop, 2)]
            data[start, stop] = {
                tuple((a*x + b) % (n + 1) for x in xs)
                for a in range(1, n + 1) for b in range(n + 1)
            }
    return data


def exact(f, rank=False):
    """Shortest path over every interval, independent of the greedy test."""
    tab = tables(len(f), rank)
    cost = [0]
    for j in range(1, len(f) + 1):
        cost.append(1 + min(cost[i] for i in range(j)
                            if f[i:j:2] in tab[i, j]
                            and f[i+1:j:2] in tab[i+1, j]))
    return cost[-1]


def affine(n, t, b):
    return tuple(1 + (t*i + b) % n for i in range(n))


def check_witness(f, starts, expected, rank_expected):
    g = inverse(f)
    print("f =", f, "inverse =", g)
    assert legal(f) and all(legal(h) for h in images(f))
    assert all(j >= i + 2 for i, j in zip(starts, starts[1:]))
    for h in (f, g):
        delta = [h[i + 1] - h[i - 1] for i in starts]
        assert all(d % 2 for d in delta)
        print("  starts", starts, "differences", delta, "endpoints", greedy(h))
    for rank, (p, q) in [(False, expected), (True, rank_expected)]:
        widths = [exact(h, rank) for h in images(f)]
        assert widths == [p]*4 + [q]*4
        assert widths == [len(greedy(h, rank)) for h in images(f)]
        print("  rank" if rank else "  index", widths)


def census(n):
    boards = list(solutions(n))
    if n == 9:
        # A separate enumeration without bit masks.
        brute = [f for f in permutations(range(1, n + 1)) if legal(f)]
        assert brute == boards
    w, W = Counter(), Counter()
    for f in boards:
        assert legal(f)
        widths = [exact(h) for h in images(f)]
        assert widths == [len(greedy(h)) for h in images(f)]
        assert widths[:4] == [widths[0]]*4 and widths[4:] == [widths[4]]*4
        w[widths[0]] += 1
        W[min(widths)] += 1
    print(n, "solutions", len(boards), "w", sorted(w.items()), "W", sorted(W.items()))
    return dict(W)


def check_sixteen():
    # Size 16 only allows factors 4 by 4, since 2 and 3 have no solutions.
    assert not list(solutions(2)) and not list(solutions(3))
    four = list(solutions(4))
    assert four == [(2, 4, 1, 3), (3, 1, 4, 2)]
    count = 0
    for A in product(four, repeat=4):
        for B in four:
            C = tuple(4*(A[j][i]-1) + B[j] for i in range(4) for j in range(4))
            assert not legal(C)
            count += 1
    print("Non-solutions among generalized compositions at 16:", count, "of 32")


def check_family():
    total = 0
    for n in range(5, 40, 2):
        for t in range(1, n):
            if gcd(t*(t-1)*(t+1), n) != 1:
                continue
            for b in range(n):
                h = affine(n, t, b)
                d, c = (t, b) if 2*t < n else (n-t, n-1-b)
                assert legal(h)
                assert len(greedy(h)) == d + int(c >= d)
                total += 1
    print("Affine family checked for odd n from 5 to 39:", total, "maps")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert census(9) == {2: 40, 3: 160, 4: 152}
    assert census(11) == {2: 16, 3: 192, 4: 1920, 5: 552}
    check_witness((5, 3, 8, 6, 11, 2, 10, 7, 9, 4, 1),
                  (1, 3, 5, 7), (5, 5), (3, 3))
    f = affine(17, 5, 0)
    assert inverse(f) == affine(17, 7, 0)
    check_witness(f, (3, 7, 10, 14), (5, 7), (5, 4))
    h = affine(17, 4, 10)
    assert inverse(h) == h[::-1]
    assert [i+1 for i in range(13) if (h[i+4]-2*h[i+2]+h[i]) % 18 == 0] == [7]
    check_witness(h, (1, 5, 10, 14), (5, 5), (5, 5))
    check_sixteen()
    check_family()


if __name__ == "__main__":
    main()
