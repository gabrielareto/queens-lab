# How far can a nearly optimal queen be from the centre?

[Full note, Theorem 1 and equation (3)](../thresholds/thresholds.pdf) · [All four cutoffs and finite certificates](../thresholds/README.md)

**Analytic result for review.** On each fixed parity of the side, the *entire families* with the first few coverage deficits eventually stabilize. A bound on the sufficient side is linear in both the number of queens and the deficit. The proof uses a local replacement and requires no search over placements.

Use the centred integer board from $-\lfloor(n-1)/2\rfloor$ to $\lfloor n/2\rfloor$ on each axis. This convention is shared with the [six-queen note](../six-queens/README.md). Let $k\ge2$, $m=k-1$, and $t\ge0$ be integral. Write $M_k(n)$ for the maximum coverage by mutually nonattacking queens, counting occupied cells, and $U_k(n)$ for the unrestricted maximum over k distinct occupied cells. Write $\rho(x)$ for the largest absolute coordinate relative to the geometric centre (a half-integer centre is allowed).

## Claims

1. If $n>14m+2+t$, every placement covering at least $U_k(n)-t$ cells is nonattacking. In particular $U_k(n)=M_k(n)$.
2. If $n\ge 33m+7+3t$, then $M_k(n+2)=M_k(n)+8k$. For **each** $0\le j\le t$, the sets of configurations at deficit exactly j from the maximum are the same on sides n and n+2, in the same integer coordinates. The assertion holds for either definition of maximum.

These are sufficient bounds. The second replaces $42m+7+3t$ in the project's earlier private draft *Linear thresholds for maximum coverage by queens* (21 December 2026, Theorem 1). The saving comes from applying the three crossings in the [frame inequality](../coverage/README.md) to an interior queen as well. This makes no claim of priority or best constants.

## Proof

**A place to move.** Put m queens anywhere. For $n\ge2m+3$, use a concentric subboard of side $2m+2$ or $2m+3$, whichever has the board's parity. At least $m+2$ of its rows and $m+2$ of its columns contain no queen even when continued across the large board. Choose that many of each. On the boundary of the rectangle spanned by the resulting grid there are $4(m+2)-4$ grid points. Each of at most $2m$ occupied diagonals hits at most two of them. At least four points are free, each with $2\rho\le2m+2$. This also constructs independent placements successively when n satisfies the bound.

If j counts frames inwards starting with 1 on the boundary, $2\rho=n+1-2j$. The project’s earlier frame formula $3n-2+2(j-1)$ for the size of one queen's shadow therefore equals $4n-3-2\rho$. This is a geometric identity for occupied cells and their attack lines.

**A lower bound on each contribution.** Remove a queen x from a configuration within t of the unrestricted optimum. Write $\Delta(z)$ for the extra coverage from putting a queen at z with the others held fixed. One queen covers $4n-3-2\rho(z)$ squares. Indeed the diagonal lengths are $n-|a+b|$ and $n-|a-b|$ about the centre, and $|a+b|+|a-b|=2\max(|a|,|b|)$. At a free point y found above, no line is shared with another queen. Each remaining queen can overlap the new shadow at most 12 times, by counting nonparallel pairs of lines. Moving from x to y can improve the score by at most t. Hence

$$
\Delta(x)\ge\Delta(y)-t\ge 4n-3-(14m+2+t).
$$

If x shares a line with another queen, at most $3(n-1)$ cells are gained. This contradicts the last bound when $n>14m+2+t$. This proves claim 1. The same replacement bound works for an independent placement within t of the independent optimum, because y preserves independence.

**Three overlaps per other queen, anywhere on the board.** Take x as the origin. Rotate the board so the longest of the four horizontal and vertical distances to an edge points in the positive first coordinate. For any other queen $(a,b)$ the following three cells belong to both shadows.

$$
(a,0),\qquad (0,b),\qquad (|b|,b).
$$

The last cell lies on the board because the available positive distance is at least $|b|$. Both a and b are nonzero. The three types are disjoint, the first is indexed by distinct a values, and the other two by distinct b values. This uses independence among **all** the queens. Consequently

$$
4n-3-(14m+2+t)\le\Delta(x)\le 4n-3-2\rho(x)-3m,
\qquad 2\rho(x)\le 11m+2+t=:h .
$$

**Adding a frame.** For $n\ge3h+1$ claim 1 applies and all the relevant independent placements lie within radius $h/2$. For one parity this is a fixed finite set of possible locations. Every intersection of nonparallel queen lines from these locations lies within radius $3h/2$. Indeed an axis offset is at most $h/2$, a diagonal offset at most h, and intersecting two diagonals gives coordinates of magnitude at most h. Intersections that miss the lattice remain off it for this parity. No two queens share a line. Each of the 4k lines gains exactly two cells on adding a frame, with all new cells distinct. Therefore **every** independent placement in this central region gains exactly 8k. All competitors within t on either board belong to this region. Comparing their scores proves claim 2.

## The least thresholds have linear order

[Section 8 of Agrawal et al.](https://arxiv.org/pdf/2508.02545#page=21) asks for growth rates of the nonattack and stabilization thresholds. For precision, define $N_1(k,t)$ and $N_2(k,t)$ as the **least** cutoffs, starting at sides that admit k distinct cells. Consider the full family of placements with coverage at least $U_k(n)-t$, allowing attacks. From the first cutoff onward every member is nonattacking. From the second onward the family at n equals the family at n+2 for every n. Setting $t=0$ gives the exact-optimum questions.

$$
\max\{k,\lfloor t/4\rfloor+1\}\le N_1(k,t)\le14(k-1)+3+t,
$$

$$
N_1(k,t)\le N_2(k,t)\le33(k-1)+7+3t.
$$

The upper bounds are the two claims above. Stabilization from any side forces nonattack there and at all later sides. Otherwise the same attacking set would persist under repeated enlargement by two, contradicting claim 1.

For $k\ge3$, the board of side $k-1$ admits k distinct cells and forces two queens into the same row. This gives $N_1\ge k$. For $k=2$ the smallest admissible side is already two. When $t<4k$, this suffices for the stated lower bound. Otherwise take $n=\lfloor t/4\rfloor\ge k$. Deleting a queen from a maximizing k-set shows $U_k(n)-U_{k-1}(n)\le4n-3$. Start with an optimal $(k-1)$-set and add a queen in a row already occupied. This is possible since $k-1<n$. Coverage cannot decrease, so the resulting attacking placement is within $4n-3\le t$ of the optimum. Therefore $N_1>n$.

In particular both least thresholds are $\Theta(k+t)$, with absolute constants. At $t=0$ this gives $k\le N_1(k,0)\le14k-11$ and $N_1(k,0)\le N_2(k,0)\le33k-26$. This conclusion concerns the size at which optimization stabilizes. It does not bound the cost of counting the optimizers.

## Contributions, AI use and verification

Gabriel Arellano’s earlier R calculations grouped squares into frames and computed the covered area at each depth. That calculation underlies the equivalent formula above. He asked for a treatment of overlaps and for explicit limits on any search as the number of queens grows. ChatGPT applied the perimeter argument of the cited domination literature to a central subboard. In the 21 December 2026 working version it used single-queen replacement to obtain the original radius and the two linear bounds. In the 26 December version it used the three guaranteed overlaps after nonattack had been proved. That order is necessary, since distinct projections of the other queens need independence.

ChatGPT generated the proof, code and finite checks in this record. The test verifies a geometric construction for individual pairs. The argument for disjointness across different queens uses the distinct rows and columns in the proof. Neither this test nor the optional algebra checks in the [full note](../thresholds/README.md) verify the universal implication from a radius bound to stabilization. The role of the finite central region is to compare maximizers on the two boards, without enumerating all subsets. The original drawing model with replacement is separate from this argument. The [contribution record](../../CONTRIBUTIONS.md#coverage-thresholds) documents the revision and its evidence. Independent human review, formal verification and priority remain open.

## Scope, checks and sources

`python3 verify.py` checks the single-queen formula, the positions of the three crossings and distinctness by row and column labels for all ordered independent pairs on sides 1 to 16. The proof for arbitrary k is analytic. It uses a finite set for comparison without iterating through it. Listing all configurations in this region could still cost exponentially much in k. The bound gives no formula for their number and never reaches $k=n$.

- H. Agrawal, S. Jahagirdar, P. Kant and U. Larsson, [*Thresholds of Queen covers*](https://arxiv.org/pdf/2508.02545#page=8), arXiv:2508.02545v2 (2026), Theorems 12 and 13 and Section 8. Background on eventual nonattack and parity stabilization of exact optima.
- J. Davies, [*Dominating n × n chessboards with n/2 queens*](https://hexagonmath.org/pdf/2612.00256v2#page=10), Hexagon 2612.00256v2 (2026), Section 4, p. 10. Empty rows, columns and the perimeter count.
- A. Karandikar and A. Dutta, [*Improved lower bounds for Queen's Domination via an exactly-solvable relaxation*](https://doi.org/10.37236/12003), *Electronic Journal of Combinatorics* 31(4), P4.38 (2024). The perimeter argument is also in the [2023 manuscript, proof of Theorem 4.1](https://www.researchgate.net/publication/370000959_Improved_lower_bounds_for_Queen%27s_Domination_via_an_exactly-solvable_relaxation). Here the chosen grid lies in a central subboard.
