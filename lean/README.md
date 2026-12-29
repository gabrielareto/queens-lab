# The general threshold theorem in Lean 4

**Target checked on 26 December 2026.** The proof of Theorem 1 works for every integer $q\ge2$ and $t\ge0$. It uses the Lean standard library and elementary finite geometry. No optimizer tables or precomputed witnesses enter these theorems.

[Read the specification first](Specification.lean) · [Proof of the three targets](Targets.lean) · [Human-readable argument](../results/thresholds/thresholds.pdf) · [Technical attribution](../CONTRIBUTIONS.md#coverage-thresholds)

| Export | Content |
|---|---|
| `Verified.bounds` | Both least cutoffs exist. $q+\lfloor t/3\rfloor+1\le N_1\le14(q-1)+3+t$ and $N_1\le N_2\le33(q-1)+7+3t$. |
| `Verified.deficits` | At every side at least $33(q-1)+7+3t$ the unrestricted maximum gains $8q$ on enlargement by two. Every exact deficit from 0 through t has the same placements in both directions. |
| `Verified.columns` | The two independent maxima exist and differ by $8q$ for $n\ge33q-26$. This gives a sufficient tail bound for a fixed column of [A376732](https://oeis.org/A376732). |

## What to inspect

The [specification](Specification.lean) imports only Std. The board contains the integer interval from $\lfloor n/2\rfloor+1-n$ to $\lfloor n/2\rfloor$ on each axis. A valid placement is an injection from `Fin q` into that board. Each set can be labelled this way. Permuting labels preserves every predicate used here. The statements make no assertion about the number of labelled placements. Scores are lengths of duplicate-free lists containing exactly the covered cells. Alignment includes the occupied square. Only `column` restricts the optimization to independent sets. Feasibility in each cutoff is witnessed by a valid placement. Explicit inequalities replace asymptotic notation.

1. [Score](Queens/Score.lean) realizes the union. [Shadow](Queens/Shadow.lean), [Perimeter](Queens/Perimeter.lean) and [Overlap](Queens/Overlap.lean) supply the closed-neighborhood identity, four free central cells and the twelve-intersection bound.
2. [Cross](Queens/Cross.lean) and [Local](Queens/Local.lean) control the radius. [Lower](Queens/Lower.lean) moves one queen to force an attack while preserving an entire column and two disjoint crossing families.
3. [Frame](Queens/Frame.lean) counts $8q$ distinct new cells. [Transfer](Queens/Transfer.lean) applies the bound on **both** boards. In particular every new near-winner fits the smaller board.
4. [Thresholds](Queens/Thresholds.lean) supplies the geometric laws to the intermediate lemmas. [Targets](Targets.lean) proves correspondence with the public specification. None of the three final statements takes a geometric law, existence of a maximum or correctness of a search as a premise.

## Reproduce from a clean checkout

Use the [pinned Lean version](lean-toolchain), 4.37.1. From this directory run

```sh
lake build
lake env lean Axioms.lean
lake env leanchecker --verbose Targets
lake comparator --paranoid --json
lake check --paranoid --json
```

The last two commands need a platform supporting Lake's sandbox. Inspect [the configuration](comparator.json) and [the challenge](Challenge.lean) first. Its three deliberate `sorry` placeholders are the comparison questions, excluded from the solution and default build. The proof modules have zero unfinished proofs. All three printed dependency lists are exactly `propext`, `Classical.choice` and `Quot.sound`.

The clean build, axiom inspection and kernel replay succeeded. The [recorded comparator run](comparator-report.json) accepted all three statements and axiom checks. All six kernel reports succeeded, including Lean default, Lean paranoid, Lean4Lean, nanoda, con-leche and con-ron. Lake's additional bubblewrap sandbox failed before dependency resolution on this host. The successful comparison used separate clean copies of this project's sources with Lake's additional sandbox off. Treat it as a local consistency check. A separate [whole-project check](check-report.json) with all six kernels also returned `accepted` on identical sources. An earlier time-limited whole-project run expired. The completed run took about 14 minutes here including the standard library. The exported environment includes a declaration of `sorryAx`, which nanoda reports as skipped and unpermitted. This is different from a proof using that axiom. Both the project axiom check and the per-target lists exclude it. The comparison challenge is outside the default solution build. The specification and proof share AI provenance. The statement still needs human review for correspondence with the intended mathematics.

No formal coverage is claimed for the odd/even translation theorem, first isolation, the finite certificate, search implementations, tables or least values for small boards. The file [formalization.yaml](formalization.yaml) records the scope. ChatGPT produced all formal code under Gabriel Arellano's direction. The [full account](../CONTRIBUTIONS.md) distinguishes the early frame model, derivation and computational checks.

## Further papers, 29 December 2026

[Scope, exact hypotheses, replay and checks](pair-review.md) for the conditional five/six-queen induction and finite list inequalities. These targets do not change the default build above. The comparator challenge is separate from the proof imports.
