# Maximum coverage by four or five independent queens

**Computer-assisted proof for review.** Count the union of occupied and attacked squares on an ordinary n by n board. All queens must be pairwise nonattacking. Write M_j(n) for the largest union, when a placement exists, and e = n mod 2.

| Column | Tail | Exact first side of this tail | Computed file, through 100 |
|---|---|---:|---|
| [A374934](https://oeis.org/A374934) | M₄(n) = 16n − 72 | 11 | [b374934.txt](b374934.txt) |
| [A374935](https://oeis.org/A374935) | M₅(n) = 20n − 108 + e | 13 | [b374935.txt](b374935.txt) |

## Frame inequality

If no queen occupies the outer ring, delete it. Each of the four lines through an interior queen loses two cells. The deleted union has size at most 8j. Otherwise turn the board so that one queen is on its top edge. Set its coordinates to (0,0), with rows increasing downwards. It covers 3n−2 cells. Every other queen (x,v), with x positive and v signed and nonzero, shares at least three cells with it.

- (x,0) on its column and the other queen's row,
- (0,v) on its row and the other queen's column,
- (|v|,v) on its diagonal and the other queen's column.

All are on the board. The three types are disjoint, and the x's and v's are separately distinct. Hence all 3(j−1) cells remain covered when the edge queen is deleted. This gives

$$
M_j(n)\le \max\{M_j(n-2)+8j,\ M_{j-1}(n)+3n-3j+1\}.
$$

Apply a branch only if feasible. At the sizes below both needed maxima exist. For j = 1 use M₁ ≤ 4n−3. For each of the next rows, write B for the claimed upper bound. The first term is at most B(n) by induction since B(n)−B(n−2) = 8j. For the second use the preceding row.

| j | B(n) | Bound if an edge is occupied | Finite checks | Start induction |
|---:|---|---|---|---:|
|2|8n−20|7n−8|15, 16|17|
|3|12n−43−e|11n−28|15, 16|17|
|4|16n−72|15n−54−e|11 through 16|17|
|5|20n−108+e|19n−86|13 through 20|21|

In the last two rows the edge test reduces to n+e ≥ 18 and n+e ≥ 22 respectively. This proves the upper bounds, subject to the 18 finite checks.

## Sharpness

Subtract floor(n/2) from both zero-based coordinates, using the same convention on even and odd sides. The following two patterns have distinct rows, columns, sums and differences.

- Four queens at (−2,−1), (−1,1), (0,−2), (1,0).
- Five queens at (−2,−1), (−1,2), (0,0), (1,−2), (2,1).

Their gains on growing the board by two are exactly 8j. All occupied axes have absolute coordinate at most 2 and the diagonal labels have absolute value at most 3. Every intersection is within [−5,5]². All lines therefore gain two cells with no new overlaps. Direct evaluation at the first side of each parity proves sharpness throughout the indicated ranges. At side 10 four queens cover up to 92, exceeding 88. At side 12 five cover up to 134, exceeding 132.

### Score versus persistence

These patterns establish scores. In the [fixed coordinates used to compare consecutive boards](../thresholds/README.md#exact-small-cases), add one to both coordinates of the displayed patterns on **even** sides. Keeping the four-queen pattern above literally unchanged in that other coordinate system scores only 118 on side 12. The different set $(-2,0),(-1,2),(0,-1),(1,1)$ scores 120 there and remains optimal with fixed coordinates on every side from 11. The [threshold proof](../thresholds/thresholds.pdf) also handles unrestricted optima and proves that no set can start earlier.

## What was checked

Run `python3 verify.py --full` here with Python 3.10+ and a C++17 compiler (GCC or Clang). The default command without the flag only checks the stored records and witnesses. The optional `--export` rebuilds the column files. No third-party Python packages are used.

1. [Python](verifica_marcos.py) tries to disprove each upper bound. With r queens missing, sort legal candidates by decreasing number of new cells, breaking ties by index. In a completion, the earliest candidate of current gain g bounds the gain of that completion by rg. If it also contains a later candidate of current gain h, the bound is (r−1)g+h. Gains can only decrease. The search keeps every completion that could beat the bound. Two deliberately false earlier thresholds return counterexamples. [Output](checked_bases.txt).
2. [C++](pair_check.cpp) computes maxima from scratch with explicit rays. A queen closest to any edge can be put by symmetry on row x in column y with x ≤ y ≤ (n−1)/2. All others lie inside the square of margin x, in strictly later rows. The prefix uses increasing cell indices. For the last pair, adding individual gains bounds their joint gain, so only pairs that might improve the current maximum need their union tested. The code starts from zero and never reads the proposed bounds. [Output](pair_check.csv).
3. The two programs agree on the 18 required comparisons. They are separate implementations from the same AI-assisted collaboration. No independent human review or Lean formalization is claimed. Both finite tests have polynomial cost in the side for the stated fixed counts, with up to O(n^(2j)) candidate placements before pruning, plus work per placement. Scaling j with n would invalidate this justification. The tail formulas use constant arithmetic work.

## Sources and scope

John King, [A374934](https://oeis.org/A374934) and [A374935](https://oeis.org/A374935) (2024). The individual entries consulted stop at side 18. Mia Muessig's [joint table for A376732](https://oeis.org/A376732/b376732.txt), indices 175–176, 194–195, 214–215 and 235–236, also covers sides 19–22 for these columns. The files here are generated from computations and the induction, with OEIS used for comparison. The auxiliary bounds agree with [A374933](https://oeis.org/A374933) and [A375116](https://oeis.org/A375116).

H. Agrawal, S. Jahagirdar, P. Kant and U. Larsson, [Thresholds of Queen covers](https://arxiv.org/pdf/2508.02545#page=14), arXiv:2508.02545v2 (2026), pp. 14–16, discuss optimal families for the broader problem allowing attacks. The 21 December 2026 project draft already contained the value 16n−72. The [revised note](../thresholds/thresholds.pdf) identifies all eventual four-queen optimizers. The independent-score proof here uses the three intersections from the start. No priority claim is made.
