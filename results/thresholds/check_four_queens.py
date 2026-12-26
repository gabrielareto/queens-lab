"""Finite part of the four-queen persistence argument in thresholds.tex.

Run with Python 3.10+ and no extra packages. Ordinary boards, fixed coordinates,
occupied squares included. No input tables, solver, recursion or symmetry quotient.
Written by ChatGPT for Gabriel Arellano's project, 26 December 2026.
The induction and the geometric proof for larger boards are in the note.
"""
from itertools import combinations, product
from math import comb


def board(n):
    axis = range(-((n - 1) // 2), n // 2 + 1)
    cells = list(product(axis, repeat=2))
    masks = []
    for x, y in cells:
        mask = sum(1 << j for j, (a, b) in enumerate(cells)
                   if x == a or y == b or abs(x - a) == abs(y - b))
        masks.append(mask)
    return cells, masks


def score(masks, ids):
    union = 0
    for i in ids:
        union |= masks[i]
    return union.bit_count()


def beats(n, masks, bound, attacking_only):
    """Test strict improvement. Each attacking set has an attacking starting pair."""
    for i, j in combinations(range(n * n), 2):
        if attacking_only and not ((masks[i] >> j) & 1):
            continue
        union = masks[i] | masks[j]
        need = bound - union.bit_count()
        if need >= 2 * (4 * n - 3):
            continue
        # The two further queens can add at most the sum of their separate gains.
        free = ~union
        gains = [mask & free for h, mask in enumerate(masks) if h != i and h != j]
        top = max(x.bit_count() for x in gains)
        possible = [x for x in gains if x.bit_count() + top > need]
        if any((a | b).bit_count() > need for a, b in combinations(possible, 2)):
            return True
    return False


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE")
    # Negative controls for both modes. The deliberately low bounds must fail.
    assert beats(9, board(9)[1], 75, True)
    assert beats(11, board(11)[1], 103, False)
    cells, masks = board(10)
    winners = [tuple(cells[i] for i in ids) for ids in combinations(range(100), 4)
               if score(masks, ids) >= 92]
    assert len(winners) == 4
    print(f"Side 10, {comb(100, 4):,} sets, four reach at least 92")
    witness = ((-2, 0), (-1, 2), (0, -1), (1, 1))
    for n in range(10, 25):
        cells, masks = board(n)
        index = {x: i for i, x in enumerate(cells)}
        bound = 16 * n - 72
        assert score(masks, [index[x] for x in witness]) == bound, n
        if n <= 12:
            observed = {score(masks, [index[x] for x in w]) for w in winners}
            assert observed == {92 + 12 * (n - 10)}, (n, observed)
            print(f"Side {n}, all four score {observed.pop()}, fixed witness {bound}")
        if n == 10:
            continue
        if n in (15, 16):
            for k, upper in [(2, 8 * n - 20), (3, 12 * n - 43 - n % 2)]:
                assert all(score(masks, ids) <= upper
                           for ids in combinations(range(n * n), k)), (n, k)
        assert not beats(n, masks, bound, attacking_only=(n >= 17)), n
    print("All checks passed. Both false bounds rejected.")


if __name__ == "__main__":
    main()
