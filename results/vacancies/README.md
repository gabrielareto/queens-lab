# How many squares are still available?

Select an unordered placement P of k independent queens uniformly among all $Q(k,n)$ such placements, when there is at least one. Let $F(P)$ be the set of cells where one more queen can legally be placed, $u(P)=|F(P)|$, and $H_{k,n}(u)$ the number of placements with that value. Occupied cells are excluded. The minimum possible value is $u_0=n^2-M_k(n)$.

## The first three frequencies for six queens

**Computer-assisted result for review.** Count distinct symmetric images separately.

| Side | Minimum $u_0$ | At $u_0$ | At $u_0+1$ | At $u_0+2$ |
|---|---:|---:|---:|---:|
|21|94|16|32|0|
|22|114|32|32|100|
|23|135|32|16|80|
|even, at least 24|$n^2-24n+158$|32|0|84|
|odd, at least 25|$n^2-24n+158$|32|0|80|

Thus **the second attainable value is two above the minimum from side 24 onward**. The transition at 23 rules out an earlier uniform cutoff for the gap. This does not imply a parity rule for all larger deficits.

Probabilities are obtained by dividing the three entries by $Q(6,n)$. For instance on side 24 exactly 116 placements out of 5,263,672,510,684 leave at most 160 cells free. The first three frequencies describe a very small part of the law. [frequencies.csv](frequencies.csv) includes denominators through side 100, obtained by formal series division from [gf_q6.txt](gf_q6.txt). The proof of the frequencies does not use this external series.

### Proof of the frequencies

1. Use the [maximum and its proof](../six-queens/README.md). For sides 21 to 35, [six.cpp](../six-queens/six.cpp) in `--bands` mode restricts the search to independent queens and retains **every** placement reaching the maximum minus two, modulo the stated symmetries. Each later chosen cell is checked against every earlier queen. The decreasing-gain bounds apply unchanged. [bands.txt](bands.txt) stores the representatives, with possible repetitions.
2. [verify.py](verify.py) reconstructs the distinct placements, counts free cells directly from their four projections and checks the table. The zero-deficit sets coincide with those from the separate unrestricted calculation. For sides 24 to 35 each of the three sets is identical to the next of the same parity wherever both sides are in that range. The coordinates have absolute value at most five.
3. For $n\ge36$, an independent placement with an edge queen has score at most $M_5(n)+3n-17=23n-125+(n\bmod 2)$ by the [frame inequality](../coverage/README.md). The gap to $24n-158$ is $n-33-(n\bmod 2)\ge3$. A placement within two of the optimum therefore has no queen on the outer frame. Removing it loses at most 48 cells, so the placement is still within two on side $n-2$.
4. Conversely all placements in the three classes at sides 34 and 35 have coordinates in $[-5,5]^2$. Their diagonal labels have magnitude at most ten, so every line intersection is inside $[-15,15]^2$. Adding a frame now gains exactly 48 cells without new overlaps. There is no migration between the three classes. Induction proves the table for all larger sides.

The [general bound](../frames/README.md) would only guarantee stabilization at 178 for $k=6,t=2$. This finite proof uses the sharper five-queen maximum.

## What the distribution tells us about counting

For arbitrary k, count a placement together with a distinguished extra queen in two ways.

$$
\sum_u uH_{k,n}(u)=(k+1)Q(k+1,n).
$$

For two new queens write $A(P)$ for the number of unordered attacking pairs in $F(P)$. Two distinct cells share at most one attack line, so $A(P)$ is the sum of $\binom{|F(P)\cap L|}{2}$ over all rows, columns and diagonals L. Double counting pairs of new queens gives

$$
\binom{k+2}{2}Q(k+2,n)=
\sum_u\binom{u}{2}H_{k,n}(u)-\sum_P A(P).
$$

This specifies exactly one additional **aggregate** needed beyond the second factorial moment for a two-step count. Calculating the two sums by visiting every P would generally be exponential. These are identities, with no such algorithm proposed here.

### Two missing rows and columns

For $k=n-2$ the free cells lie at the four corners made by the two empty rows and columns. Missing spacings of equal length form a square. Both opposite pairs then attack diagonally. In a nonsquare rectangle only opposite pairs work. Let $R_u$ count nonsquare cases with u available cells. Let $R_2^{\rm opp}$ count just those nonsquare cases with two available opposite corners. Then

$$
\binom{n}{2}Q(n,n)=2R_4+R_3+R_2^{\rm opp}.
$$

With one row and column missing, the corresponding simpler relation is $H_{n-1,n}(1)=nQ(n,n)$.

**Failure of a local rule.** In zero-based coordinates on the 4-board, queens at (0,1) and (3,2) leave (1,3) and (2,0), a legal pair. Queens at (0,0) and (1,3) leave (2,1) and (3,2), which attack diagonally. Both have two available cells. A rule using only this number per placement cannot determine completions. A global relation between aggregate counts could still exist.

On this board 24 pairs leave one cell, eight leave two incompatible cells, four leave two compatible cells, and eight leave three cells with one compatible pair. Thus $(4+8)/6=2=Q(4,4)$. The code checks the 120 unordered pairs of board cells and the 16 subsets of a rectangle in each of two shapes. There is no enumeration over growing k. The outstanding problem is to compute the aggregate correction without constructing the placements.

## Reproduction and data credit

Run `python3 verify.py`, or `python3 verify.py --full` to repeat the fixed-depth C++ search. Use `--export` to rebuild the CSV. This calculation has the [same fixed-six cost limitation](../six-queens/README.md) as the optimization. The finite computation and its Python checker share project provenance.

Bill Parker (Mind37), [*The top eight coefficients of the q-queens counting quasipolynomial, for every q*](https://doi.org/10.5281/zenodo.25073358) (2026), [data/queens/gf_q6.txt](https://github.com/Mind37/q-queens-coefficients/blob/7c585e29687776c4cd91ab73c224f81be3308dd4/data/queens/gf_q6.txt), unchanged, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The file gives numerator and denominator in ascending powers. The script checks its digest and the first ten nontrivial coefficients against the archived placement counts. We rely on the supplied rational series for subsequent denominators.
