# Queens Lab

[![Lean verification](https://github.com/gabrielareto/queens-lab/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/gabrielareto/queens-lab/actions/workflows/verify.yml) · [Verification scope](audit/README.md) · [Archived evidence](evidence/README.md)

Reproducible results on ordinary square chessboards. The focus is counting independent queens, maximizing coverage and understanding which further placements are possible.

[Guía en español](LEEME.md) · [Sequence index](SEQUENCES.md) · [Contributions and limits](CONTRIBUTIONS.md) · [Adding a result](docs/workflow.md)

## Computing the n-queens constant

[Ask for an interval of a specified width](results/simkin-alpha/README.md), reproduce a calculation with 129 shared significant digits, or check a saved witness without running the solver. Two Lean packages cover an exhaustive approximation theorem and conditional estimates. The interval for the constant still depends on mathematical and numerical steps outside Lean.

## Peaceable queens on odd boards

When can the two opposing armies reach the numerical threshold of Davies's exact reduction? A fixed integer basis works for **every odd side $n\ge5\cdot10^{28}$**. The Lean proof supplies both armies on one board. The exact integer program and the aggressor bound of two use [Davies, Proposition 5.1](https://hexagonmath.org/pdf/2612.03110v1#page=14). The all-sizes conjecture remains open.

[Note and proof coverage](results/odd-queens/README.md) · [Lean package](https://github.com/gabrielareto/queens-lab/tree/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4) · [Conditional interfaces for future proofs](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/Example.lean)

## The typical width of n-queens solutions

For a uniform ordinary solution, how many consecutive intervals are needed to describe its values by separate modular affine rules on odd and even indices? The number divided by n tends in probability to **1/4 on even boards and 4/11 on odd boards**, in all eight orientations. The least counterexample to Mikhailovskii’s Conjecture 3.4 has order 11.

[Paper](results/width/width.pdf) · [Proof and reproducible checks](results/width/README.md) · [Lean certificate at 11](results/width/lean/README.md) · [Contributions and limits](results/width/CONTRIBUTIONS.md)

The [finite extension](results/width/lean/WidthMinimum.lean) proves minimality at order 11. See [the precise challenge](audit/MinimumChallenge.lean). The previously archived verification covered three results at order 11 only. The limit laws remain paper arguments.

## Two follow-up papers

[Published versions, sources and checks](docs/papers.md) · [Lean scope](lean/pair-review.md) · [Production record](CONTRIBUTIONS.md#two-follow-up-papers)

* **[Optimal and near-optimal covers by five and six queens](https://hexagonmath.org/2612.11675v1)** (Hexagon 2612.11675v1). Five queens on side 17 have 20 optimal placements. Six queens on side 21 attain 347 in 16 ways. The [evidence](results/bands/README.md) covers the top three score levels, exact transitions and parity tails.
* **[Row and column information in random queen placements](https://hexagonmath.org/2612.11677v1)** (Hexagon 2612.11677v1). How many pairs of row and column reports capture a fixed fraction of legal placements? The [argument](results/signals/README.md) includes biased labels, a counterexample to simple balance and applications to other matching problems. It constrains explicit lists. The concentration proof is not formalized.

## Linear thresholds for maximum queen coverage

[Hexagon 2612.08609v1](https://hexagonmath.org/2612.08609v1) · [Manuscript](results/thresholds/thresholds.pdf) · [Lean 4 proofs](lean/README.md) · [Evidence and source package](docs/hexagon.md) · [Small cases](results/thresholds/README.md)

Four queens illustrate the distinction. One fixed pattern can win at every size from **11**. The entire family only stabilizes by parity from **15**. The [finite test](results/thresholds/README.md#a-finite-test-for-an-infinite-tail) explains how a calculation on finitely many boards can settle an infinite tail.

How large must the board be for all optimal k-queen covers to be nonattacking, and for the family of optimizers to stop changing when a frame is added? For the **least** such cutoffs we obtain

$$
k+1\le N_1(k)\le14k-11,\qquad N_1(k)\le N_2(k)\le33k-26\quad(k\ge2).
$$

Both grow linearly in k. Allowing a deficit of $t$ squares gives the joint order $\Theta(k+t)$. [Theorem 1 in Lean](lean/Specification.lean) includes the strengthened lower bound $k+\lfloor t/3\rfloor+1$ and the equality of every exact deficit family. The [analytic argument](results/frames/README.md) addresses the order-of-growth question in [Agrawal et al., Section 8](https://arxiv.org/pdf/2508.02545v2#page=21) and covers any fixed shortfall from the maximum. These bounds are sufficient, often loose, and open for review.

A separate [parity argument](results/thresholds/README.md#persistence-across-odd-and-even-boards) guarantees a permanent winner for every even number of queens. The [first appearance of an isolated queen](results/thresholds/README.md#first-isolated-queen) has an explicit formula.

## A boundary case with six queens

**A small check with a surprising outcome.** Six mutually nonattacking queens cover **347 squares** on a 21 × 21 board. The 346-square configurations discussed on [p. 16 of Agrawal et al.](https://arxiv.org/pdf/2508.02545v2#page=16) therefore miss the maximum on this board. The value 347 is also in [A376732, item 216](https://oeis.org/A376732/b376732.txt). Here is an explicit witness, a test of all 441 squares and a separate argument for optimality.

![Six queens on side 21. Their score increases by 42 on side 23, where a different pattern wins.](results/six-queens/transition.svg)

```sh
python3 results/six-queens/check_witness.py
```

## What is established, and how

$Q(k,n)$ counts unordered placements of k pairwise nonattacking queens on an n by n board. Distinct symmetric images count separately. $M_k(n)$ is the largest number of occupied or attacked cells among such placements. The number of free cells is the number of possible single insertions. In the threshold results $U_k(n)$ allows attacking queens. Always distinguish these two domains when comparing small boards.

| Result | Main finding | Evidence and limits |
|---|---|---|
| [Placement counts](results/placements/README.md) | One complete extra row for A348129 passes a second comparison. | Audit of archived results. Eighteen entries on later sides lack a separate cell-level check. |
| [Four and five queens](results/coverage/README.md) | $M_4=16n-72$ from 11, $M_5=20n-108+(n\bmod 2)$ from 13. | Frame induction and 18 finite bounds checked in Python and C++. |
| [General frame bound](results/frames/README.md) | Each deficit from 0 to t has a stable family within each parity for $n\ge33(k-1)+7+3t$, $k\ge2$. | [Lean proof](lean/Targets.lean). Sufficient threshold, no enumeration of the families. |
| [Isolation and persistence](results/thresholds/README.md) | An exact formula for $N_3$, an odd/even criterion for a permanent optimum and all four least cutoffs for 2–4 queens. | Analytic proofs plus 61 board records. Two programs agree on 45 complete families. |
| [Six queens](results/six-queens/README.md) | $M_6(21)=347$. From 22, $M_6=24n-158$ with 32 optimizers at each size. | Computer-assisted proof, including unrestricted coverage from 21. |
| [Vacancy distribution](results/vacancies/README.md) | From side 24, six queens can leave the minimum number of free squares or two more, never exactly one more. | Exact first three frequencies. A two-insertion identity explains where geometry enters the counting problem. |

Gabriel Arellano's earlier frame and shadow calculations motivated the coverage work. Arellano selected the general theorem for verification. ChatGPT developed the proofs, programs, Lean formalization and verification runs. The auxiliary parity proof and finite results remain outside Lean. See the [technical record](CONTRIBUTIONS.md#coverage-thresholds) for sources, scope and dates. Independent human review is outstanding. The fixed-queen calculations do not give a scalable exact count for $k=n$. No OEIS submission is implied by these files.

## Reproduce

Run these commands from the repository root with Python 3.10 or later. No third-party Python packages are needed.

```sh
python3 tools/check.py
python3 tools/check.py --full
```

The first command verifies the saved outputs, witnesses and consistency checks. The second also builds the C++17 programs using GCC or Clang, replays the finite searches and cross-checks the 21-board without symmetry reduction. Use `CXX=clang++` to select Clang. Tested on Linux with Python 3.12 and GCC 14. Checks run offline in temporary build directories. Neither command reruns the historical exponential placement count.

## Related projects

[Counting nonattacking queens with trees and cycles](https://github.com/gabrielareto/q-queens-c9) maintains the connected coefficients and the original placement records. [Green 97](https://github.com/gabrielareto/green97) maintains the separate asymptotic argument and its review status. Reuse an existing proof by linking to a specific revision. Keep a single source for each result.
