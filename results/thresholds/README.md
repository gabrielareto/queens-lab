# Linear thresholds for maximum queen coverage

[Ten-page manuscript](thresholds.pdf) · [LaTeX source](thresholds.tex) · [Threshold table](thresholds.csv) · [All finite checks by side](boards.csv) · [Eventual placements](stable.csv)

**Research record, 26 December 2026.** Theorem 1 now has a [complete Lean proof of the explicit bounds and deficit statements](../../lean/README.md). For integers $q\ge2$ and $t\ge0$,

$$
q+\lfloor t/3\rfloor+1\le N_1(q,t)\le14(q-1)+3+t,\qquad
N_1(q,t)\le N_2(q,t)\le33(q-1)+7+3t.
$$

Both least cutoffs have order $q+t$. Moving a queen along its column to force an attack proves the lower bound. For the upper bounds, near-maximizers on **each** board fit the common central region. [The independent maximum corollary](../../lean/Targets.lean) supplies a tail bound for every fixed column of A376732. Theorem 4, Proposition 5 and Lemma 6 are analytic. Theorem 7 is computer-assisted. These auxiliary results remain outside Lean. [Evidence, reproducibility and upload scope](../../docs/hexagon.md).

## What changes at each threshold?

On the ordinary square board, maximize the union of occupied and attacked cells over **all** sets of k distinct queens. Attacking queens are allowed. The note and CSV files call k by the name q. Use the same coordinates on every side, from $-\lfloor(n-1)/2\rfloor$ to $\lfloor n/2\rfloor$ in each direction. Rotations, reflections and translations are counted separately when they produce distinct sets.

| Symbol | Event | Where to check |
|---|---|---|
| $N_1$ | From this side onward, every maximizing placement is nonattacking. | Theorem 1, pp. 2–4 |
| $N_2$ | From here the set of all maximizers is unchanged by adding a frame, going from n to n+2. | Theorem 1 and Lemma 6 |
| $N_3$ | Last side **before the first** maximum cover with an isolated queen. | Proposition 5, pp. 5–6 |
| $N_4^{\mathrm{con}}$ | First side from which **one fixed set** wins at every consecutive side. It may keep tying with other winners. | Theorem 4, pp. 4–5 and Theorem 7, pp. 6–7 |

The definitions use least cutoffs for the first, second and fourth events. The third records the last side before the first appearance. No monotonicity of the isolation property after its first appearance is assumed.

## Exact small cases

| Queens | $N_1$ | $N_2$ | $N_3$ | $N_4^{\mathrm{con}}$ | Eventual odd family | Eventual even family | Persistent from $N_4^{\mathrm{con}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 9 | 10 | 2 | 8 | 16 | 16 | 10 |
| 3 | 8 | 12 | 2 | 10 | 32 | 8 | 8 |
| 4 | 10 | 15 | 3 | **11** | 8 | 10 | 6 |

**Four queens.** On side 10 the maximum is 92. All four winners still win at 11. None belongs to both eventual families. All six members of the intersection cover just 88 on side 10, and every one attains the maximum at every side from 11. One witness is

$$
\{(-2,0),\,(-1,2),\,(0,-1),\,(1,1)\}.
$$

The [earlier account by John King](https://oeis.org/A374934) describes the knight pattern beyond 10 for independent queens. Our fixed-coordinate assertion compares against every set, including attacking sets. It also excludes every earlier starting side, subject to the finite checks. The score is $16n-72$ from 11, while the family still changes until 15. Checking just two adjacent boards gives a false positive at 10.

**Two queens.** At side 8 the attacking pair $(0,0),(0,1)$ and the persistent pair $(-1,-1),(0,1)$ both cover 44 squares. The second keeps winning. The first shows why $N_4^{\mathrm{con}}(2)=8<9=N_1(2)$ is possible under the stated convention. The proposed ordering on p. 21 of the source therefore needs qualification if these are interpreted as least cutoffs. The sufficient nonattack cutoffs 10 and 9 reported on p. 8 for two and three queens still work.

**Occupied cells.** Equation (2) uses the multiplicity of closed neighbourhoods. When using attack-only multiplicities for overlaps one must add the number of occupied squares attacked by another queen. For two adjacent queens on the 2 by 2 board the radial, attack-overlap and occupied corrections are each 2. Thus the loss is 6 and the coverage is $2(4\cdot2-3)-6=4$. The check is included in [verify.py](verify.py).

## Linear bounds

The [frame proof](../frames/README.md) is the shorter route to the general result. For placements within t squares of maximum coverage, both least thresholds have order $k+t$. The original marginal estimate is equation (3) on p. 3 of the note. The three crossings on p. 4 reduce the sufficient bound for $N_2(k,t)$ from $42(k-1)+7+3t$ to $33(k-1)+7+3t$. At $t=0$ the two upper bounds are $14k-11$ and $33k-26$.

## Persistence across odd and even boards

Write $L_0,L_1$ for the eventual minimum losses on odd and even boards. A placement C has loss $D_n(C)=k(4n-3)-\mathrm{cov}_n(C)$, with occupied cells included in coverage. For an independent placement translated by $-(u,v)$, its eventual loss separates into a translation-invariant overlap term plus

$$
\sum_i |x_i-y_i-a|+\sum_i |x_i+y_i-b-\varepsilon|,
\qquad a=u-v,\quad b=u+v,\quad a\equiv b\pmod 2.
$$

Here $\varepsilon=0$ on odd boards and 1 on even boards. The two diagonal medians give the following conclusions.

- For **even k**, each median interval contains consecutive integers. Every translation class optimal in either eventual family has a representative in both. The losses coincide and a permanent winner exists.
- For **odd k**, each median is unique. One board type pays an extra unit within each class. The eventual losses differ by at most one. Equal losses force disjoint families, since any fixed translate changes its loss by an odd number. If the losses differ by one, the entire cheaper family lies in the other. Thus a permanent winner exists exactly in this second case.

**Five queens.** For sufficiently large n, Theorem 1 identifies unrestricted coverage with the [independent five-queen maximum](../coverage/README.md). Subtracting $20n-108+(n\bmod 2)$ from $5(4n-3)$ gives $L_0=92$ and $L_1=93$. Every eventual odd-side optimum therefore also wins on sufficiently large even boards. The argument does not identify the least starting side. For six queens the [separate calculation](../six-queens/README.md) gives the least starting side 22.

## First isolated queen

An isolated queen needs all other queens outside its closed neighbourhood. The smallest such neighbourhood, at a corner, has $3n-2$ cells. Thus $k\le1+(n-1)(n-2)$ is necessary. For $k\ge3$, at the first side satisfying this inequality, put a queen at a corner, use one free cell in each other row and fill the remaining places outside that corner's reach. Every row is occupied, giving full coverage. Two queens have a direct witness on side 3. Therefore

$$
N_3(k)=\left\lceil\frac{3+\sqrt{4k-3}}{2}\right\rceil-1.
$$

Equivalently, $N_3(k)=1+\mathrm{A000194}(k-1)$ by the [nearest square root](https://oeis.org/A000194) inequalities on page 6. At side 3, 8 of 28 winning pairs include an isolated queen. At side 4 none of 12 do. For 50 queens the last excluded side is 8 and the first possible side is 9. This concerns an optimum with **at least one** isolated queen. Other queens in it can attack each other.

## A finite test for an infinite tail

Let $\ell_k(n)$ denote the least loss over all k-sets. A fixed placement cannot reduce its loss when a frame is added. A placement using the new edge has loss at least $n-1+\ell_{k-1}(n)$. Suppose the preceding minimum loss is already constant along the parity starting at b. If

$$
b+1+\ell_{k-1}(b)>\ell_k(b)
$$

and **every** maximizer at b is independent and retains its loss at $3b-2$, the whole family persists forever along this parity. At $3b-2$ every relevant line intersection of these configurations already fits. The strict edge bound excludes new ties. The test can succeed later than the least threshold. For example, four queens certify at 25 and 26, then the saved earlier families locate $N_2(4)=15$.

## Reproduce

Run from this directory with Python 3.10+ and a C++17 compiler for the full check.

```sh
python3 verify.py
python3 verify.py --full
python3 check_four_queens.py
python3 check_transitions.py
```

- The short check reads the three archived tables, checks the certificate inequalities, scores all stored limiting placements at the bases and their enlarged boards, and tests early failures, ties and coordinate conventions. It relies on the saved families for completeness.
- The full check reruns [the Python search](covers.py), compares all three tables and checks the **entire** optimizer sets against [unpruned C++ enumeration](direct.cpp) for 2–4 queens and sides 2–16. All 45 comparisons agreed. At $(2,16)$ the comparison uses the family certified at side 14. Above side 16 only the Python search and analytic certificate are used. The base search is bounded by four queens and side 26. The C++ arrays hold at most 256 cells. The largest score is 256. At fixed k the candidate count is at most $\binom{n^2}{k}$. No computation here supplies a uniform efficient method for growing k.
- The full check also runs [a separate translation test](check_parity.py) on 2,598 independent placements of sizes 2 through 6 on the fixed 6 by 6 board. The offset test uses a bounded grid. The universal claim rests on the median proof. Optional `python3 check_core.py` uses Z3 via `libz3.so.4`. Fourteen selected arithmetic implications passed, including two for the improved radius. These algebra checks leave the proof of search completeness to the argument on p. 7.
- [A second certificate](check_four_queens.py) checks the finite inequalities on page 8. Four winners attain 92 at side 10, all score 116 at side 12, and the permanent placement scores 120 there. Both deliberately low bounds must fail. This check uses no CSV input. The [transition tests](check_transitions.py) use direct ray tracing for the two-queen isolation example and the frame-gain counterexample, plus integer checks on the nearest-square formula.
- To regenerate the three CSVs in a new directory, run `python3 covers.py --out reproduced`. In [stable.csv](stable.csv), `parity` means n modulo 2. Thus 0 is even and corresponds to $\mathcal F_1$ in the note. For a clean build of the exact source in the ZIP see [packaging](../../docs/hexagon.md).

## Contributions, AI use and verification

Gabriel Arellano's earlier R code used concentric frames, the coverage of a single queen at each frame and unions of attack regions. The frame formula equals equation (1) in this note. Arellano asked to preserve and reconcile the earlier arguments with the later improvements. ChatGPT developed the mathematical arguments, exposition, Python and C++ implementations, checks and integration. The [technical record](../../CONTRIBUTIONS.md) distinguishes initial ideas from proofs, inherited computations and tests in this revision. Both implementations have the same project provenance. This working record does not claim independent scholarly review, established priority, human certification or a solution for the number of placements. The detailed statement is on page 10. During formalization ChatGPT derived the stronger lower bound and produced all Lean definitions and proofs. A separate local comparison accepted the three direct statements. No human assessment of their correspondence with the mathematics is documented. The next useful independent check is to verify the passage from one translation class to the global odd-k alternative in Theorem 4.

## Sources

H. Agrawal, S. Jahagirdar, P. Kant and U. Larsson, [*Thresholds of Queen covers*](https://arxiv.org/abs/2508.02545v2), arXiv:2508.02545v2, 6 August 2026. See [p. 3](https://arxiv.org/pdf/2508.02545v2#page=3) for the coordinates, [p. 8](https://arxiv.org/pdf/2508.02545v2#page=8) for Theorems 12–13 and [p. 21](https://arxiv.org/pdf/2508.02545v2#page=21) for the questions, including the conjecture concerning four queens. Equation (2) in the note explains the occupied-square correction when using the internal loss of their Definition 2. The perimeter sources are listed in the [frame proof](../frames/README.md).
