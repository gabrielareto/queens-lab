# A signed two-sweep algorithm for counting nonattacking queens

This standalone branch holds the substantive Lean development, the independent statement module and the experiments for the paper of the same name. The package is licensed under [Apache-2.0](LICENSE). The companion paper has a separate distribution. DP622 is a historical project label. It carries no complexity claim.

## What changes at the middle row

On an ordinary square board, a forbidden cell excludes occupancy and never screens an attack. For any positive side $n$, any allowed cells $U$ and any $k\ge0$, count unordered sets of exactly $k$ allowed cells with distinct rows, columns, differences and sums of coordinates. There is one empty placement and no placement of size greater than $n$. Symmetric images remain distinct. All coefficients can be returned together. No toroidal identifications or symmetry quotient are used.

Sweep from both edges. A key after $p$ rows contains the occupied columns $C$ and a selected set $I$ of physical diagonal labels. Start with one copy of the empty key. A row is skipped or receives a queen in a free permitted column. Let $X$ be its two labels, empty on a skip. For each $O\subseteq X$ emit the new columns and $M=(I\setminus X)\cup O$, multiplying by $(-1)^{|I\cap X|}$. Keep visible destinations passing the tests and add equal keys over the integers. Visibility means meeting the next row in sweep order at a board column. At the end this reference row may be outside the board.

Between consecutive touches of a diagonal one can either leave it unselected or mark it and pay a minus sign on closing. Hence a repeated touch cancels in the unfiltered sum. For each internally legal placement the surviving masks are visible subsets of touched labels. Across a balanced cut match equal masks, require disjoint occupied columns, group by total degree and multiply by $(-1)^{|M|}$. Summing over the subsets of the common diagonals kills every pair with a common attack.

Filtering a signed recurrence requires care. The exact tests are in [Challenge.lean](Challenge.lean), especially `Scaled.condition`. One cost inequality holds on every internally legal prefix. The remaining inequalities, indexed by every shift from zero to $p$, and two scheduling tests propagate backwards on relevant predecessor terms. Within each slope a schedule assigns each mark a distinct delay and a distinct free arrival column using the same assignment. The slopes are checked separately. For a common mask each opposite placement witnesses the required future tests. These facts preserve cancellations even for prefixes with internal attacks.

For $n=2a+1$, stop both sweeps after $a$ rows, retaining planned heights $a$ on top and $a+1$ below. Invert one step for each requested target $M$ by reading $I=(M\setminus X)\cup J$ for $J\subseteq X$, with sign $(-1)^{|J|}$. In the last bottom query one can drop the costs and scheduling tests, keeping row eligibility and visibility. This works because a nonzero top factor supplies the requisite witness. At side three with only the center allowed, selecting both diagonals through it gives bottom value one under the relaxed query and zero under the full tests. The top factor vanishes. See [the failure tests](experiment/tiny.cpp) also for the necessity of the disjointness hypothesis.

## Paper to Lean

All names start with `DP622.`. [comparator.json](comparator.json) lists the nine exact targets. The two modules live in separate environments. They are never imported together. The definitions in the statement module were transcribed from this development. Separate readings checked the formal language against the mathematical interpretation.

| Paper | Target | Quantifiers and guarantee |
|---|---|---|
| Theorem 1 | `Scaled.countZ` | For $n>0$, $a+b=n$, $a,b\le\lceil n/2\rceil$, any $U,k$, the fully guarded integer join equals the number of cell sets. Either balanced cut works. |
| Theorem 2 | `Scaled.oddZ` | For $n=a+(a+1)$ query only supported central masks of the top table. Ordinary row eligibility and bottom visibility remain mandatory. Includes $n=1$. |
| Theorem 2 | `Scaled.sharedZ` | The same count uses one prefix when allowed cells are invariant under row reflection. Reflect the prefix mask and reapply the short tests to get the top factor. |
| Section 4 | `Scaled.query_stepZ` | For $n>0$, $p<A$ and any mask a query with all tests gives the next integer slice, for either direction. |
| Section 3 | `Scaled.runZ_eq` | For $n>0$ the integer and real-test sparse tables agree for every planned height and step. This only scales tests. |
| Section 3 | `Grouped.run_eq` | For $p\le A$ each aggregated entry equals the sum over permitted rook prefixes with those columns, including potentially conflicting prefixes. |
| Theorem 2 | `Grouped.pair_entry` | At the odd cut every product with disjoint columns agrees for any mask, even outside the center. The real-test statement transfers by `runZ_eq`. The bottom entries alone can differ. |
| Section 4 | `Grouped.candidates_cover` | For $p<A$, a forward pass that ignores occupied columns and the cost and scheduling tests covers the next support by mask. Extra candidates are possible. |
| Theorem 3 | `Grouped.read_bound` | For fixed source mask, direction, row index and side, a finite **set** of targets makes at most $4n+1$ requests counted as triples of target mask, row choice and old incident subset. |

The multiplier for reading one indexed source follows since $J=I\cap X$ is forced and $M\cap X$ has at most four choices per column or one for a skip. The statement says nothing about the time to find or process a group. The specification defines query values per output column set. The C++ implementation batches columns. Neither that optimization nor packed arithmetic, memory, full running time or an exponential base is verified by these targets. No ETH assumption enters the proofs.

## Reproduction and limits

Use the repository root, the specified Lean release through elan and the checked-in Lake manifest. Fetch the Mathlib cache before building. Keep the pinned dependency revisions.

```sh
lake exe cache get
lake build Solution Challenge
lake env python3 verify.py
(cd experiment && bash check.sh)
```

The standalone comparison script builds the files separately in temporary directories, compares printed types and supporting definitions, and lists proof dependencies. Python 3.10 or later is recommended. The optional `--fresh` replays dependencies with `leanchecker` when available. Expected proof placeholders occur only in Challenge. Solution has none. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Printed equality is a diagnostic. The [preflight workflow](.github/workflows/palomar.yml) calls a pinned independent pipeline with Comparator, checks report provenance and runs the finite tests separately. Consult the run for the exact commit. A preflight is distinct from official verification, registry inclusion and editorial review.

## Origins and reuse

The row frontier, board splitting and disjoint-sum identity have antecedents. [PRIOR.md](PRIOR.md) gives pinpoint references and comparisons, including the previous Why3 work on backtracking. The mathematical increment here concerns the tested signed recurrence, the odd-cut product and the inverse query bound. This project developed its own statement and proof from Mathlib. It imports no earlier queens formalization and certifies no external implementation. The full-board specialization counts OEIS A348129. No priority claim is made.

Gabriel Arellano directed the investigation. He reports no mathematical proof personally checked and understood. ChatGPT and collaborating agents developed the proofs, implementation, tests, reviews and prose. [CONTRIBUTIONS.md](CONTRIBUTIONS.md) traces the transfers, uncertainties and role of each contribution. [experiment/README.md](experiment/README.md) explains the finite evidence and negative comparisons.

For a new pruning rule the first obligations are backward propagation and an opposite-side witness. For a new join implementation the fixed mathematical test is equality of each disjoint-column product. A practical follow-up should compare all coefficients with direct search at the same memory limit.
