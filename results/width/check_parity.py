#!/usr/bin/env python3
"""Exact tests of the short-piece reduction. No sampling or external data."""
from collections import Counter
from itertools import product
from math import comb
from check_width import greedy, inverse, legal, solutions


def dynamic(x):
    """Minimum pieces of length at most four, by all last pieces."""
    cost = [0]
    for j in range(1, len(x) + 1):
        cost.append(1 + min(cost[i] for i in range(max(0, j-4), j)
                            if all(x[k] == x[k+2] for k in range(i, j-2))))
    return cost[-1]


def capped(x):
    """Read the pair comparisons at the next start. Truncate the last jump."""
    i = count = 0
    while i < len(x):
        count += 1
        if i+2 >= len(x) or x[i] != x[i+2]:
            i += 2
        elif i+3 >= len(x) or x[i+1] != x[i+3]:
            i += 3
        else:
            i += 4
    return count


def bit_tests():
    # The recurrence counts words via independent jumps. Empty suffix costs zero.
    hist = [Counter({0: 1})]
    for n in range(1, 16):
        by_words = Counter()
        for x in product(range(2), repeat=n):
            d = tuple(u ^ v for u, v in zip(x, x[2:]))
            y = list(x[:2])
            for z in d:
                y.append(y[-2] ^ z)
            assert tuple(y) == x
            value = capped(x)
            assert dynamic(x) == value
            by_words[value] += 1
        weighted = Counter()
        for step, mult in ((2, 2), (3, 1), (4, 1)):
            j = max(n - step, 0)
            for k, count in hist[j].items():
                weighted[k+1] += (2**(n-j))*mult*count
        assert weighted == Counter({k: 4*c for k, c in by_words.items()})
        hist.append(by_words)
    print("All 65534 nonempty binary words through length 15 passed.")
    print("Fair-bit counts, length 15:", sorted(hist[15].items()))


def odd_test(f):
    n = len(f)
    x = tuple(u % 2 for u in f)
    c, w = capped(x), len(greedy(f))
    starts = [i for i in range(n-4) if (f[i]+f[i+4]-2*f[i+2]) % (n+1) == 0]
    assert 0 <= c-w <= len(starts)
    # Reconstruct the erased symbols even when the windows overlap.
    copy = list(f)
    for i in starts:
        copy[i+4] = None
    for i in starts:
        copy[i+4] = (2*copy[i+2]-copy[i]) % (n+1)
    assert tuple(copy) == f
    return w, c, len(starts), x


def census():
    print("n Q_n sum_w sum_W sum_capped sum_T max_parity_fiber num_parity_words")
    for n in (5, 7, 9, 11, 13):
        total = sw = sW = sc = st = 0
        freq = Counter()
        for f in solutions(n):
            assert legal(f)
            w, c, t, x = odd_test(f)
            total += 1
            sw += w
            sW += min(w, len(greedy(inverse(f))))
            sc += c
            st += t
            freq[x] += 1
            assert sum(x) == (n+1)//2
        assert len(freq) <= comb(n, n//2)
        print(n, total, sw, sW, sc, st, max(freq.values()), len(freq))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    bit_tests()
    census()
