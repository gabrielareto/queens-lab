# One corner is enough

**Queen vertex denominators** · Research note for review · 1 January 2027

[Two-page illustrated proof](Parker-corners.pdf) · [Text and starting coordinates](Note.md) · [Lean statements](lean/Question.lean) · [Proof checks](PROOF-CHECK.md) · [Contributions](CONTRIBUTIONS.md)

The first part of [Question 2, p. 8](https://mind37.com/computational-worlds/results/queens-vertex-denominators-paper.pdf#page=8) has an affirmative answer. Every q ≥ 9 admits a vertex whose least denominator exceeds F_q. For q ≥ 15 one can require 10d > 11F_q. The exact maxima, their optimal growth and the counting periods remain undetermined here.

The shortcut starts with the occupied corner (56, 37) in Parker’s ten-queen example. Add (0, 93), then (−93, 0). At each step the old long side becomes the new short side, and the sum of the two sides becomes the new long side. Coprime differences in the old coordinates keep that span equal to the least denominator after normalization. The note also gives seven sizes that contradict Chaiken, Hanusa and Zaslavsky’s Conjecture 6.5.

**Verification.** The proofs were checked locally with Lean 4.33.1. The repository’s main Lean workflow covers other results. The [proof record](PROOF-CHECK.md) separates the formal claims from the mathematical arguments linking them to the published definitions.

## A quick check

Run these commands from `results/vertex-denominators/` using Python 3.9 or later with assertions enabled. Both checks run offline with the standard library.

```sh
python3 check/check_sources.py
python3 check/verify_extensions.py
```

The first command restores Parker’s import line in memory and compares the resulting bytes with the original Git blob identifiers. It also checks that changing one byte changes the result. The second builds the full active systems from the coordinates with rational arithmetic and checks 69 configurations through q = 32.

| Route | Starting configuration | First extra point in Parker's coordinates | Result |
|---|---|---|---|
| A | Table 2, q = 9 | (0,61) | A starts 37, 56, 93, 149 |
| B | Table 3, q = 11 | (−82,0) | B starts 109, 152, 261, 413 |
| C, Figure 1 | Table 3, q = 10 | (0,93) | The same long spans as A from q = 10 |

The verifier uses the last corner and the longer axis in the original coordinates. Lean uses a new coordinate frame after each step. A and C give distinct arrangements. At q = 10 the least squared distances in their integer models are 18 and 4. Every subsequent point is separated from the old box by at least the previous long span, so these minima persist. The finite run also tests a missing incidence, a nonprimitive dilation and a denominator greater than Fibonacci that still divides the proposed lcm. See [exact.txt](logs/exact.txt).

## Rebuilding the proof

The original proofs and this extension use Lean 4.33.1 and Mathlib commit [0df444a360](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With Lean and Lake installed, start at `results/vertex-denominators/` in a fresh copy. The first two commands obtain dependencies and the binary cache. They can require several gigabytes.

```sh
cd lean
lake update
lake exe cache get
lake env bash recheck.sh
```

The script compiles the source in a new temporary directory with warnings treated as errors, checks the statement types, tests the proof dependencies on Parker’s uniqueness results and checks the transitive axioms of the main declarations. For an additional, much more resource-intensive replay, use `lake env bash recheck.sh --replay`. This asks Lean’s own kernel to replay Verification and its imports from an empty environment, then to replay Consequences over its imports. No independent implementation of the kernel is implied.

## What is formal here

| File in lean/ | Main content |
|---|---|
| Question.lean | Independent target. A labeled point of the closed real cube is uniquely specified by all active column, row, difference, sum and boundary equations. Its denominator is the minimum positive multiplier clearing both coordinates of every queen. |
| Geometry.lean | Incidences, rigidity up to two translations and a common real scale, integral coordinates and primitiveness. Shift, quarter turn and attachment at an origin constrained by a row and a diagonal. |
| Normalize.lean | Three actual boundary fixations give uniqueness in the full ambient space. Integral differences force the least denominator. Ready.step proves the box recurrence. |
| Queens9Vertex.lean, Queens11Vertex.lean | Parker’s proofs, with narrower imports. Copyright © 2026 Bill Parker, Mind37. See [the MIT notice](lean/PARKER-LICENSE.txt). |
| Seeds.lean | Applies Queens9.unique and Queens11.unique after affine correction. This also handles a putative realization of zero scale without dividing by the scale. |
| FirstSteps.lean | The original 9 and 11 witnesses and the two preparatory steps yielding 56 × 37 and 152 × 109. |
| Answer.lean | Corner.answer, familyA, familyB and tenPercent. The recurrences and inequalities are proved for all the indicated sizes. |
| Direct.lean | A separate proof of rigidity for the 10-queen coordinates and the shorter route in Figure 1. |
| LCM.lean | Prime-power obstruction proved from the factorization of a finite lcm. Seven concrete sizes, including 26 and 31 from B. |
| Verification.lean | Statement checks and tests of dependencies and axioms. |
| Consequences.lean | Bounds for every upper bound and the seven exclusions for any common multiple. A negative control detects the loss of leastness. |

### Correspondence with the geometry

A singleton intersection of all active equations is equivalent to the definition in [Chaiken, Hanusa and Zaslavsky, IV, §2](https://arxiv.org/pdf/1807.04741v1#page=4). If a subsystem determines the point, all active equations determine it. Conversely, uniqueness in the ambient space forces rank 2q, so one may take 2q independent rows. Equal indices supply tautologies. Coincident labels and attacks are allowed by the arrangement. The examples have distinct points. This last assertion follows from their coordinates and each new queen lying outside the old box.

The paper calls the largest denominator Δ_q. There are finitely many possible systems and the corners supply vertices. A single witness therefore suffices. The formal bound applies to any upper bound. The formal lcm exclusion applies to any common multiple, in particular the lcm D_q of all vertex denominators. These bridges use the definitions of maximum and lcm. The formal development does not enumerate the entire arrangement, compute its maximum, or assert that all integers through F_q occur. The explicit matrix ranks and distinctness are also checked separately by the finite program.

### Sources and attribution

- Bill Parker (2026), [*Counterexamples to the Fibonacci conjecture for vertex denominators of nonattacking queens*](https://mind37.com/computational-worlds/results/queens-vertex-denominators-paper.pdf), revision of 12 December, Tables 2–3, Propositions 4–5, §§5–6. [Paper and code v1.0.3](https://doi.org/10.5281/zenodo.25109600). [Original Lean files](https://github.com/Mind37/queens-vertex-denominators/tree/908bbcfe158210450c9df74a4e85bd8ad8b0e47b/lean).
- S. Chaiken, C. R. H. Hanusa and T. Zaslavsky (2020), [*A q-Queens Problem IV. Attacking configurations and their denominators*](https://doi.org/10.1016/j.disc.2019.111649), Discrete Mathematics 343(2), 111649, §§2 and 6. The convention here is Parker’s F₁ = F₂ = 1, consistent with Example 6.3.
- Gabriel Arellano directed this investigation. ChatGPT and AI agents found the extensions, developed the proofs, wrote the new code and text, and ran the checks. See [contributions and limits](CONTRIBUTIONS.md). No human verification of the extension or claim of priority is implied.
