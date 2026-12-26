"""Reproduce the finite tables in Four thresholds for maximum queen coverage.

Run with Python 3.10+ and no third-party packages.  The optional --direct check
needs the output of the C++17 program direct.cpp.  See README.md.
"""
import argparse
import csv
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def first_size(q):
    return isqrt(q - 1) + 1


def same_line(x, y):
    a, b = abs(x[0]-y[0]), abs(x[1]-y[1])
    return a == 0 or b == 0 or a == b


def independent(C):
    return all(not same_line(x, y) for x, y in combinations(C, 2))


@lru_cache(maxsize=2)
def board(n):
    lo = -((n-1)//2)
    I = range(lo, lo+n)
    cells = [(x, y) for x in I for y in I]
    closed = [sum(1 << i for i, z in enumerate(cells) if same_line(x, z))
              for x in cells]
    for x, mask in zip(cells, closed):
        twice_radius = max(abs(2*t - int(n % 2 == 0)) for t in x)
        check(mask.bit_count() == 4*n-3-twice_radius, ('neighbourhood', n, x))
    return cells, closed


def solve(n, q):
    """Minimize loss, preserving ALL ties, without using previous board data."""
    check(1 <= q <= 4 and first_size(q) <= n <= 26, ('outside certified grid', q, n))
    cells, neighbourhoods = board(n)
    h = 4*n-3
    best, optima = q*h, set()

    def visit(prefix, covered, pool):
        nonlocal best
        r = q-len(prefix)
        loss = len(prefix)*h - covered.bit_count()
        if len(pool) < r or loss > best:
            return
        if not r:
            if loss < best:
                optima.clear()
                best = loss
            optima.add(tuple(cells[i] for i in sorted(prefix)))
            return
        # The rank is recomputed after each insertion. Each completion has
        # one least-ranked member in this node's order.
        free = ~covered
        rank = sorted((h-(neighbourhoods[i] & free).bit_count(), i) for i in pool)
        for j, (d, i) in enumerate(rank):
            if j+r > len(rank) or loss+r*d > best:
                break
            if r > 1 and loss+sum(v for v, _ in rank[j:j+r]) > best:
                break
            tail = []
            if r > 1:
                for e, k in rank[j+1:]:
                    if loss+(r-1)*d+e > best:
                        break
                    tail.append(k)
            visit(prefix+(i,), covered | neighbourhoods[i], tail)

    visit((), 0, range(n*n))
    check(optima, ('empty output', n, q))
    return best, optima


def scan_loss(n, C):
    """Second evaluation using row scans rather than subset masks."""
    rows = {x for x, y in C}
    cols = {y for x, y in C}
    sums = {x+y for x, y in C}
    diffs = {x-y for x, y in C}
    I = range(-((n-1)//2), n//2+1)
    check(all(x in I and y in I for x, y in C), ('outside board', n, C))
    covered = 0
    for x in I:
        if x in rows:
            covered += n
        else:
            Y = cols | {p-x for p in sums} | {x-m for m in diffs}
            covered += sum(y in I for y in Y)
    return len(C)*(4*n-3)-covered


def shift_class(C):
    a, b = min(C)
    return tuple((x-a, y-b) for x, y in C)


def certified_tables():
    bases = {(0, p): 0 for p in (0, 1)}
    records, table, thresholds, families = {}, [], [], []
    for q in range(1, 5):
        a = first_size(q)
        n = a
        while (q, 0) not in bases or (q, 1) not in bases:
            p = n % 2
            L, O = solve(n, q)
            bad = sum(not independent(C) for C in O)
            check(all(scan_loss(n, C) == L for C in O), ('scan', n, q))
            records[q, n] = L, O
            prior = bases[q-1, p]
            old = records[q-1, prior][0] if q > 1 else 0
            ok = (n >= prior and n+1+old > L and bad == 0 and
                  all(scan_loss(3*n-2, C) == L for C in O))
            if ok:
                bases.setdefault((q, p), n)
            table.append((q, n, L, q*(4*n-3)-L, len(O), bad, int(ok)))
            n += 1
        end = n-1

        def optimal(s):
            return records[q, s][1]

        even, odd = [bases[q, p] for p in (0, 1)]
        E, F = optimal(even), optimal(odd)
        le, lo = records[q, even][0], records[q, odd][0]
        if q % 2 == 0:
            check(le == lo and E & F, ('even parity', q))
            check({shift_class(C) for C in E & F} ==
                  {shift_class(C) for C in E | F}, ('translation classes', q))
        else:
            check(abs(le-lo) <= 1, ('odd parity loss', q))
            check(bool(E & F) == (le != lo), ('odd persistence', q))
            if le != lo:
                check((E if le < lo else F) <= E & F, ('containment', q))
        for p, O in enumerate((E, F)):
            for C in sorted(O):
                families.append((q, p, ' '.join(f'({x},{y})' for x, y in C)))
        if q == 1:
            continue
        N1 = 1+max([a-1]+[s for s in range(a, end+1)
                            if any(not independent(C) for C in optimal(s))])
        N2 = 1+max([a-1]+[s for s in range(a, end-1)
                            if optimal(s) != optimal(s+2)])
        N3 = (isqrt(4*q-4)+3)//2  # ceil((3+sqrt(4q-3))/2)-1
        # Calculate N3 independently from the first optimal set with an isolate.
        def has_isolate(C):
            return any(all(x == y or not same_line(x, y) for y in C) for x in C)
        first_isolate = next(s for s in range(a, end+1)
                             if any(has_isolate(C) for C in optimal(s)))
        check(N3 == first_isolate-1, ('isolate', q))
        common, N4 = E & F, 'inf'
        for s in range(end, a-1, -1):
            smaller = common & optimal(s)
            if not smaller:
                break
            common, N4 = smaller, s
        if q == 4:
            witness = ((-2, 0), (-1, 2), (0, -1), (1, 1))
            check(witness in common and scan_loss(10, witness) == 60, 'witness')
            check(all(scan_loss(s, witness) == 60 for s in range(11, end+1)),
                  'witness loss')
        thresholds.append((q, N1, N2, N3, N4, len(E), len(F), len(common),
                           even, le, odd, lo))
    # Shared optimizers on two successive boards need not persist.
    ten, eleven = (records[4,n][1] for n in (10,11))
    permanent = records[4,bases[4,0]][1] & records[4,bases[4,1]][1]
    check(len(ten)==4 and ten <= eleven and not ten & permanent, 'two-side false positive')
    return records, bases, table, thresholds, families


def direct_check(path, records, bases):
    # direct.cpp uses ordinary indices in [0,n*n), without centered coordinates.
    brute = {}
    for line in path.read_text().splitlines():
        q, n, value, *indices = map(int, line.split())
        check(len(indices) == q and len(set(indices)) == q, 'malformed subset')
        b = n if (q, n) in records else bases[q, n % 2]
        check(b <= n, ('uncertified', q, n))
        loss, _ = records[q, b]
        check(value == q*(4*n-3)-loss, ('maximum', q, n))
        off = (n-1)//2
        C = tuple((i//n-off, i % n-off) for i in indices)
        brute.setdefault((q, n), set()).add(C)
    check(set(brute) == {(q, n) for q in (2, 3, 4) for n in range(2, 17)},
          'wrong comparison grid')
    for (q, n), found in brute.items():
        b = n if (q, n) in records else bases[q, n % 2]
        check(found == records[q, b][1], ('family mismatch', q, n))
    print('C++ enumeration matches all 45 complete families.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct', type=Path, help='output of direct.cpp')
    parser.add_argument('--out', type=Path, help='write tables to a new directory')
    args = parser.parse_args()
    records, bases, table, thresholds, families = certified_tables()
    if args.direct:
        direct_check(args.direct, records, bases)
    if args.out:
        args.out.mkdir(exist_ok=False)
    for name, head, data in [
            ('boards', 'q n loss maximum optima attacking_optima certificate', table),
            ('thresholds', 'q N1 N2 N3 N4con even odd common_at_N4 b_even loss_even b_odd loss_odd', thresholds),
            ('stable', 'q parity configuration', families)]:
        rows = [head.split()]+[list(map(str, row)) for row in data]
        if args.out:
            with (args.out/(name+'.csv')).open('w', newline='') as f:
                csv.writer(f, lineterminator='\n').writerows(rows)
        else:
            with Path(__file__).with_name(name+'.csv').open(newline='') as f:
                check(rows == list(csv.reader(f)), name+' table mismatch')
        if name == 'thresholds':
            for row in rows:
                print(*row)
    print('Tables written.' if args.out else 'All three reference tables agree.')


if __name__ == '__main__':
    main()
