# Six queens and the exceptional 21 × 21 board

**Result for review.** A short example settles a lower bound. The exact maxima and thresholds use a separate computer-assisted proof. These scopes have different verification requirements.

## A witness that needs no optimization software

On the integer square [−10,10]² put the queens at

```text
(−10,10)   (−1,0)   (0,−2)   (1,1)   (2,−1)   (3,2)
```

All six values in each of the four projections x, y, x+y, x−y are distinct. Counting occupied or attacked cells, the row totals in increasing x order are

```text
21 12 14 16 16 16 16 14 12 21 21 21 21 21 13 15 16 16 17 15 13
```

Their sum is **347**. There are 94 free cells. Run [check_witness.py](check_witness.py) with Python 3 to inspect just the 15 pairs of queens and the 441 squares. This example already excludes 346 as a maximum, even if attacks between queens are allowed. The number 347 also appears at index 216 in [Mia Muessig's table for A376732](https://oeis.org/A376732/b376732.txt). We make no claim to be the first to report it.

![A corner pattern scores 347, then 389 on the larger board. A persistent pattern scores 394 there.](transition.svg)

## Precise comparison

H. Agrawal, S. Jahagirdar, P. Kant and U. Larsson, [*Thresholds of Queen covers*](https://arxiv.org/abs/2508.02545v2), arXiv:2508.02545v2 (6 August 2026), define the board and coverage on [p. 3](https://arxiv.org/pdf/2508.02545#page=3). Their [p. 16](https://arxiv.org/pdf/2508.02545#page=16) lists four representatives for odd sides starting at 21 and assigns coverage 346 on that board. The discrepancy concerns optimality at this size. The general existence theorem on [p. 8](https://arxiv.org/pdf/2508.02545#page=8) is compatible with a later transition. This note does not identify a cause of the discrepancy.

Use their centred grid from −floor((n−1)/2) to floor(n/2) in each dimension. In particular the two central coordinates for even boards are 0 and 1. This convention matters when comparing configurations across consecutive sizes. We use M for the independent maximum, U for the unrestricted maximum and O for the full set of unrestricted optimizers, counting distinct images separately.

## Proposed theorem

For six queens,

$$
 M_6(21)=U_6(21)=347,\qquad M_6(n)=U_6(n)=24n-158\quad(n\ge22).
$$

All optimizers are independent for n ≥ 21. There are 16 distinct optimizers at n = 21. Every one of them scores 389 at side 23. From side 22 the family is constant for each parity, with 32 configurations for each parity and 16 common to both. One configuration optimal on *every* side from 22 onwards is

```text
(−2,2)   (−1,0)   (0,−2)   (1,1)   (2,−1)   (4,3)
```

Thus **22 is the least common cutoff for parity stabilization** and **22 is the first side admitting a configuration optimal at every later side**. These are the least $N_2(6)$ and $N_4^{\mathrm{con}}(6)$ in the [four-threshold convention](../thresholds/README.md), interpreting Theorem 13 and the [consecutive-board question on p. 21](https://arxiv.org/pdf/2508.02545#page=21). The 21 and 23 families are disjoint, excluding every earlier cutoff for either statement.

[Independent column A374936, sides 6 through 100](b374936.txt). John King's [individual entry](https://oeis.org/A374936) ends at 18 in the snapshot checked. The joint table continues to side 22. For example sides 23, 24 and 25 give 394, 418 and 442.

## Finite proof on sides 21 to 47

[six.cpp](six.cpp) includes *every* placement of six distinct cells in this range, allowing attacking pairs. It searches for all placements reaching the proposed value or higher, modulo the following harmless repetition. Choose a queen of largest individual coverage g in a placement. By a symmetry move that cell to row x, column y with 0 ≤ x ≤ y ≤ (n−1)/2 in zero-based array coordinates. The other five single scores cannot exceed g. Every symmetry orbit therefore contributes at least one branch. Ties can give more than one.

The procedure uses a strict limit one below the proposed value. It removes a root if 6g cannot beat that limit and a later candidate of single gain h if 5g+h cannot beat it. Given any partial placement, rank the remaining distinct cells by current gain, with an index tie-breaker. Every completion has a first cell in this ranking. If r cells are needed and this first cell has gain g, their total gain is bounded by the sum of the first r gains of that suffix. It is also bounded by (r−1)g+h when a later candidate of current gain h is used. Each bound holds because marginal gains decrease as the covered set grows. The two bounds decrease along their respective loops, justifying the early exits. No branch meeting the target can be lost. Once a cell is chosen, only the later candidates are retained, then ranked again. The last step records **all** hits.

[full.txt](full.txt) records each side, target, calls to the recursive search and raw hits, followed by the hit coordinates. [verify.py](verify.py) reconstructs the full sets under the eight symmetries with duplicate removal. Reflection sends x to −x on odd boards and to 1−x on even boards. It counts uncovered cells directly from the four projections and checks all resulting sets, not just their sizes. Every hit has exactly the stated score and no attacks. The families for n and n−2 match for n = 24 through 47. For n ≥ 22 in this finite range, all coordinates have absolute value at most four. The reported counts and intersections follow by direct comparison. [audit21.py](audit21.py) also checks the exceptional side by casting rays and omitting the symmetry reduction. It recovers exactly the same 16 placements. The implementations share the decreasing-gain principle.

## Passage to every larger side

Write e = n mod 2. For n ≥ 48 use the following upper bounds Bⱼ for one through six queens.

| j | Bⱼ |
|---:|---|
|1|4n−3|
|2|8n−20|
|3|12n−43−e|
|4|16n−72|
|5|20n−108+e|
|6|24n−158|

The first five independent bounds are established in the [frame proof](../coverage/README.md). Prove the unrestricted bounds for j ≤ 5 in order. If a pair attacks, remove one member of the pair. One entire line through it is still covered by the other queen. At most 3(n−1) cells can be lost on the other lines. For each j = 2,…,6, direct subtraction gives Bⱼ₋₁ + 3(n−1) < Bⱼ at 48 and 49. The gap increases by two every two sides. Thus this argument also excludes an attacking six-queen placement at or above the target.

For six independent queens, a queen on the outer frame gives at most B₅ + 3n − 17 by the three intersections per other queen. This is strictly below B₆ for n ≥ 48. With no queen on the frame, deleting it loses at most 48 cells. By induction from sides 46 and 47, the upper bound is B₆(n−2)+48 = B₆(n). Equality forces the remaining placement to be optimal on the smaller board.

Conversely every optimizer at sides 46 and 47 has all coordinates in [−4,4]. Its diagonal labels have absolute value ≤ 8. Every crossing lies in [−12,12]². All 24 lines are distinct within their own directions, so on adding any further frame each gains two cells and none of these gains overlap. Every smaller optimizer persists. This proves equality of the optimal families within each parity, completing the induction. In particular the result concerns the maximum and the family, not a count of all independent placements.

## Reproduction and limits

From this directory, the following commands need Python 3.10+ and, for the full run, a C++17 compiler (GCC or Clang).

```sh
python3 check_witness.py
python3 verify.py
python3 verify.py --full
python3 audit21.py
```

The full run recomputes both transcripts in the default C++ mode. The separate [vacancy study](../vacancies/README.md) uses the same program in independent `--bands` mode. For sides 6–20 only, the C++ program enforces independence and finds the maximum by binary search with an explicit [witness for each side](prefix.txt). Those small sides are separate from the proof for n ≥ 21. To rebuild the table use `python3 verify.py --export`. [figure.py](figure.py) draws the diagram.

The depth is fixed at six. There are at most O(n^12) candidate ordered placements before pruning, with polynomial work per node. A bit represents a square, and the algorithm never iterates over all bit vectors. Its finite search does not supply a scalable counting algorithm for growing numbers of queens. This is AI-assisted mathematics with reproducible checks. Human review and formal verification remain open.
