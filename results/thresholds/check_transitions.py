"""Small adversarial examples for the threshold argument. No project imports."""
from itertools import combinations, product
from math import isqrt


def score(n, queens):
    lo, hi = n // 2 + 1 - n, n // 2
    cells = set(queens)
    for x, y in queens:
        for i, j in product((-1, 0, 1), repeat=2):
            if (i, j) == (0, 0):
                continue
            u, v = x + i, y + j
            while lo <= u <= hi and lo <= v <= hi:
                cells.add((u, v))
                u, v = u + i, v + j
    return len(cells)


def require(got, expected):
    if got != expected:
        raise ValueError((got, expected))


def main():
    # An independent pair, doubled radius 2. At 5 the next frame loses
    # one new cell to an intersection. The sufficient bound is 3*2+1.
    pair = ((1, 0), (-1, -1))
    require(score(7, pair) - score(5, pair), 15)
    require(score(9, pair) - score(7, pair), 16)
    # First appearance of isolation does not imply persistence.
    for n, counts in [(3, (28, 8)), (4, (12, 0))]:
        axis = range(n // 2 + 1 - n, n // 2 + 1)
        full = [(x-a, y-b) for (x, y), (a, b) in combinations(product(axis, repeat=2), 2)
                if score(n, ((x, y), (a, b))) == n*n]
        require((len(full), sum(0 < abs(i) != abs(j) > 0 for i, j in full)), counts)
    # Round sqrt(q-1) to the nearest integer using only integer arithmetic.
    # Verify both adjacent capacity inequalities, including boundary ties.
    for q in range(2, 10002):
        r = 1 + (isqrt(4*(q-1)) + 1)//2
        require((r-1)*(r-2) < q-1 <= r*(r-1), True)
    print("Frame, isolation and nearest-square boundary tests passed.")


if __name__ == "__main__":
    main()
