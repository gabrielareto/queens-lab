# Prior work on exact queen counts

Counting by occupied lines, splitting a board and summing disjoint pairs by inclusion–exclusion all have direct precedents. The narrower question here is which states a signed row recurrence can safely discard. On an odd board, a further question is whether one can reconstruct the middle row one diagonal mask at a time.

## What follows from earlier methods

**Reported by authors.** Igor Rivin and Ramin Zabih aggregate feasible partial placements by their occupied lines. They forget exhausted diagonals and bound the row-major frontier by $3n+O(1)$ lines. For $n$ queens they obtain $O^*(8^n)$ time and space, suppressing polynomial factors. They credit the technique of §3.2 to John Lamping. See [*A dynamic programming solution to the n-queens problem*](https://www.cs.cornell.edu/~rdz/Papers/RZ-IPL92.pdf#page=3), *Information Processing Letters* **41**(5), 253–256 (1992), §§3–3.2, Theorems 3.2–3.4 and acknowledgment. Their [*An Algebraic Approach to Constraint Satisfaction Problems*](https://ijcai.org/proceedings/1989/0045.pdf#page=6), IJCAI 1989, 284–289, p. 289, already gives the row-major time bound.

MIT Hardness Group, Josh Brunner, Erik D. Demaine, Timothy Gomez, Markus Hecher and Meryl Zhang give the $O^*(8^n)$ time bound for $n$ queens with arbitrary forbidden squares through which attacks pass. See [*ETH Lower Bounds for n-Queens: Time Waits for Nobody*](https://erikdemaine.org/papers/Queens_IWOCA2025/paper.pdf#page=12), [IWOCA 2025, LNCS 15885, 287–301](https://erikdemaine.org/papers/Queens_IWOCA2025/), Definition 2.3 and Theorem 5.1, pp. 3 and 12 of the author manuscript. This upper bound is unconditional.

**Interpretation.** The same frontier bound works for every $k$ at once. Allow an empty row, omit the requirement to fill exhausted rows and columns, and retain the set of occupied columns. After a row there are at most $n$ column bits and $n-1$ crossing diagonals of each slope. The final column count gives the degree. This adaptation is our observation. The full-board triangle itself is tabulated by Alois P. Heinz, [OEIS A348129](https://github.com/oeis/oeisdata/blob/30d06c8aa21bf96e356b80bf03ef403dd71aac66/seq/A348/A348129.seq), revision 23 (2021), definition and examples.

## The join and the role of signs

**Reported by authors.** Andreas Björklund, Thore Husfeldt, Petteri Kaski and Mikko Koivisto factor a weighted disjoint sum into signed products of sums over supersets. They restrict the transform to subsets of supported sets. See [*Counting Paths and Packings in Halves*](https://arxiv.org/pdf/0904.3093#page=4), arXiv:0904.3093v1 (2009), §2, equation (1), p. 4 and Theorem 1, p. 5.

**Interpretation.** Fix disjoint column sets for the two halves. Let $f(A)$ count legal placements in one half with occupied crossing diagonals exactly $A$, and define $g$ on the other half. The unpruned marked entry is the superset sum $\widehat f(M)=\sum_{A\supseteq M} f(A)$. Equation (1) gives

$$
\sum_{A\cap B=\varnothing} f(A)g(B)
=\sum_M(-1)^{|M|}\widehat f(M)\widehat g(M).
$$

That identity explains the sign at the cut. During a sweep the continuation tests must retain the predecessors needed for cancellation. At the middle row the relaxed reconstruction need only agree with the guarded value after multiplication by the upper entry for disjoint columns. Equality of the two lower tables would be stronger and can fail.

## Earlier board decompositions

**Reported by authors.** These examples concern $k=n$.

- 萩野谷 一二, [*NQueens 問題への新しいアプローチ（部分解合成法）について*](https://deepgreen.game.coocan.jp/NQueens/sig-GI26-11.pdf#page=4), *IPSJ SIG Technical Report* **2011-GI-26**(11), 1–8 (2011, Japanese), §§2.2–2.3, pp. 4–5, equation (4), and [§4, p. 7, Figure 12](https://deepgreen.game.coocan.jp/NQueens/sig-GI26-11.pdf#page=7). QJH forms top and bottom halves from quadrants, tests diagonal compatibility and treats odd boards by the positions of queens on the central row and column.
- Evgeny Kluev, [*N Queens Count Solutions*](https://github.com/EvgenyKluev/N-Queens-Count-Sol/blob/580f44458d14a3352bf37ccd58d9f0b96de41c05/quadrants1.h#L44-L54), C++ source (2022), also [lines 183–205](https://github.com/EvgenyKluev/N-Queens-Count-Sol/blob/580f44458d14a3352bf37ccd58d9f0b96de41c05/quadrants1.h#L183-L205). The code stores one half and queries it from the other. Odd boards start by fixing one or two central-line queens.
- Sergii Cherepanov, [*ColorSplit: Counting n-Queens Solutions by Splitting the Board into Colors*](https://github.com/SergeyChere/colorsplit-nqueens/blob/f55d49f445da5ad52c63fef33b7596d16ff6bb89/paper/body.tex#L54-L69), [November 2026 manuscript](https://github.com/SergeyChere/colorsplit-nqueens/blob/f55d49f445da5ad52c63fef33b7596d16ff6bb89/paper/colorsplit.tex#L48-L50), §3. Opposite colors share no diagonal. Tables match by complementary row and column sets. See also Peter Allen Webb, [*pnqueens*](https://github.com/peterallenwebb/pnqueens/blob/c08604b11509720f0cbb64d7e554c645127f8284/src/main.rs#L1-L23), Rust source (2026), lines 1–23.

**Interpretation.** Here a middle row may be empty. The query reconstructs all column sets for one requested mask from an indexed prefix, so the cost argument must count repeated reads across distinct requests. A board partition alone gives no such bound.

## Other comparisons and limits

**Reported by authors.** Gleb Ryzhakov and Ivan Oseledets describe a $3N$-bit state in [*Constructive TT-representation of the tensors given as index interaction functions with applications*](https://arxiv.org/pdf/2206.03832#page=23), arXiv:2206.03832v2 (2022), §B.5, p. 23. Zong-Yue Liu, Hai-Jun Liao and Lei Wang present an exact row transfer in [*Statistical mechanics of the N-queens problem*](https://arxiv.org/pdf/2605.10326#page=7), arXiv:2605.10326v2 (2026), §VI, pp. 6–7, equation (19).

Jean-Christophe Filliâtre verifies an abstraction of a full-board backtracking counter in [*Verifying Two Lines of C with Why3: An Exercise in Program Verification*](https://kam.mff.cuni.cz/~spring/media/papers/5/why3-two_lines.pdf#page=11), VSTTE 2012, LNCS 7152, 83–97, §§4.2 and 5, pp. 93–94. He explicitly distinguishes the abstraction from the C program. The analogous boundary here separates the mathematical recurrence from its machine implementation.

**Not verified.** The publisher supplied the abstract and opening text of Matthias R. Engelhardt, [*A group-based search for solutions of the n-queens problem*](https://www.sciencedirect.com/science/article/pii/S0012365X07000386), *Discrete Mathematics* **307**(21), 2535–2551 (2007). **Full text not accessed.** No detailed comparison with its discussion of Rivin–Zabih is made. Engelhardt’s [*My search algorithm for the n queens problem*](https://www.nqueens.de/sub/SearchAlgorithm.en.html), improvements 1, 2, 4 and 5, separately describes lookahead, dynamic branching and splitting a toroidal search into runs.

This selective review followed exact counting, holes, subset transforms, board partitions, tensor methods and verification through papers, their references and public source repositories. It excludes performance comparisons across machines, estimates and claims of priority. The linked manuscripts and code were inspected at the indicated passages. No earlier implementation was benchmarked for this comparison.
