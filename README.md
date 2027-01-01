# A uniform entry bound for peaceable queens on odd boards

**Lean 4.37.1 · Mathlib 4.37.1 · Apache-2.0**

Let $M(n)$ be the largest common army size on the ordinary square board. Queens of the same colour may share lines. Queens of different colours cannot. For every odd $n\ge5\cdot10^{28}$, we construct a single placement with both counts at least $T(n)-h$, where

$$h=16600+31\sqrt n/10^{12},\qquad \sqrt n\ge10^9(h+200000).$$

Here $T(n)$ is the algebraic approximation of [Jason Davies, *Peaceable Queens on Odd Squares*, Hexagon 2612.03110v1 (2026)](https://hexagonmath.org/pdf/2612.03110v1#page=11). A fixed integer basis controls the linear and quadratic rounding losses for both colours. This proves the numerical premise of his [Proposition 5.1, p. 14](https://hexagonmath.org/pdf/2612.03110v1#page=14). The proposition supplies the exact program and the surplus bound in the written corollary. **Both upper conclusions are outside the compared declaration.**

[Paper, independent mathematical checks and evidence](https://github.com/gabrielareto/queens-lab/tree/main/results/odd-queens) · [Lean reference](Challenge.lean) · [Proved statement](Solution.lean) · [Client examples](Example.lean)

## What is compared

The only Comparator target is `OddQueens.entry_bound`. The [Challenge](Challenge.lean) imports only Mathlib. It writes out the largest root, positive scale, ordinary integer diagonals, real threshold and joint witnesses. Its sole deliberate placeholder specifies the question. [Solution](Solution.lean) imports the actual proof and does not import the question. Never import both files together.

- [Statement](OddQueens/Statement.lean) defines the equivalent maximum-size formulation. [Bridge](OddQueens/Bridge.lean) proves root existence, identification of scales and equivalence for arbitrary thresholds by attainment and trimming. Use `OddQueens.uniform` or `OddQueens.on_board` in a client.
- [Rounding](OddQueens/Rounding.lean) and [Data](OddQueens/Data.lean) control a common displacement. [Counting](OddQueens/Counting.lean) counts the two armies. [Ray](OddQueens/Ray.lean) combines the real estimates with the geometry. [Lower](OddQueens/Lower.lean) specializes to the reals.
- [Join](OddQueens/Join.lean) proves conditional composition lemmas and preserves the A308632 zero convention. These are separately checked Lean results outside Comparator's single target. All new board declarations are namespaced to allow coexistence with the original statement.

## What another formalization can supply

Import `OddQueens.Join`. Set $M=M(n)$ and let `packed w b` mean that your admissible data yield counts $w,b$. You control this predicate. [Example.lean](Example.lean) compiles with abstract arguments and no placeholders.

1. **Packing.** Under the quantitative test and $M>0$, start with a hypothetical placement of sizes $M,M+3$. Produce **one** packed pair with $w+b\ge2M+2$ and $w+2b\ge3M+3$. A swapped orientation must still meet both inequalities. Localization and admissibility need proof.
2. **Realization.** For each packed pair realize two armies of the common size $s=\min(\lfloor(w+b)/2\rfloor,\lfloor(w+2b)/3\rfloor)$. The two inequalities force $s\ge M+1$, contradicting maximality.

Pass these proofs to `surplus_of_packing`, then use `large_odd_of_surplus`. A direct proof of `DaviesSurplusAt n` also works. This interface is sufficient for the gap alone. It never postulates the full integer optimization theorem. See [Davies §§5.2–5.4](https://github.com/jasondavies/peaceable-queens-odd/blob/fba941bc102544564ea50765f372f6a75a95ec51/paper/main.tex#L1066-L1188) and [his arithmetic lemmas](https://github.com/jasondavies/peaceable-queens-odd/blob/fba941bc102544564ea50765f372f6a75a95ec51/lean/Program.lean). Those files are not imported.

With the surplus input for large odd sides, `all_iff_remaining` still asks for all positive even sides and all smaller positive odd sides. `transport` accepts external sequence functions together with proofs of pointwise equality on positive sides. At $M=0$, A308632 is zero by convention even when an empty army can coexist with three opposing queens.

## Reproduce

From this checkout with elan, GNU coreutils, Bash and Python 3 on Linux, run

```bash
lake exe cache get
lake build Challenge Solution OddQueens.Join
lake env lean Example.lean
bash verify.sh
lake env bash compare.sh /tmp/odd-exports-$$
```

The last command needs an enabled Comparator sandbox. It runs the bundled checkers on the exported declarations. If an export exists but the local sandbox could not start, use `lake env bash replay-export.sh /path/to/exports` for direct con-ron and NanoDa checks of the solution. That narrower test does not run the statement comparison, authenticate the export, or replace the full workflow.

The project workflow runs the pinned full Palomar preflight on GitHub Actions. A signed report binds a run to source. Only an authorized later submission and registration can produce a registry entry. See the accompanying evidence for actual outcomes.

## Contributions

Gabriel Arellano selected the problem, prioritized preserving integer quotas in a geometric construction, required adversarial checks and directs and maintains this project. OpenAI systems derived the argument, produced the basis and certificates, formalized the proof, conducted automated reviews and drafted the text. The maintainer reports no part of the proof personally checked and understood. Agent reviews share some tooling and are not human peer review. See [metadata](formalization.yaml) and [NOTICE](NOTICE) for provenance and credits.
