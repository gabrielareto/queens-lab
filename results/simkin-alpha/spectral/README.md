# Quantitative local iteration in Lean

This directory contains a conditional result on a **finite-dimensional** real normed space of samples. It separates the analytic inputs from the stability proof and verifies the entire chain from these inputs through rounded linear iterations to a bound on the error at the end of one level.

The target is in [SpectralATarget.lean](SpectralATarget.lean). The proofs, control examples and axiom checks are in [SpectralA.lean](SpectralA.lean), in the `SpectralA` namespace. There is no dependency on the separate finite enumeration proof, the numerical solver, the value of the queen constant or a work precision.

## What is proved

1. Given the nine assumptions in `Bounds`, `stability_and_reserve` proves that the frozen operator is bijective, with inverse norm at most 7690, and proves the finite Richardson guarantee. The factor $239/240$ is **derived** by polarization and interpolation in `Bounds.continuous` and `Bounds.weighted_step`. The discrete matrix need not be symmetric.
2. With $b$ the nonlinear residual, the threshold is $\tau=\min(10^{-31}2^{-j},\|b\|/4096)$. Given $\|b\|\le 1303$, a sequence starting from zero with additive rounding error at most $\tau/(4\cdot10^9)$ in each Richardson update reaches defect at most $\tau$ by iteration $240(j+132)$. The proof in `Bounds.after_steps` tracks the **perturbed residual itself** by induction, including arbitrary different error directions at each step. This argument also applies to exact arithmetic.
3. Given `LocalData` as well, `Bounds.level` proves existence and uniqueness of the nonlinear root in the closed ball of radius $10^{-18}$ about the seed. It bounds the error relative to that root for every trajectory of $j$ corrections from the seed meeting `Allowed`. Each correction must either satisfy the mixed defect test or come from a reserve run satisfying the rounding hypothesis. The final bound `budget j` tends to zero by `budget_limit`, independently of the dimension. This is a bound within each discrete system. The limiting equilibrium as the systems change is a separate question.

## How to read the assumptions

| Formal object | Intended application and remaining obligation |
|---|---|
| $E$, $F$, $T$ | Nodal maximum norm, continuous weighted real inner product, and piecewise interpolation. Their definitions and estimates for the actual profiles are outside this module. |
| $J$, $R$, $A$ | Frozen Jacobian, division by the nodal diagonal factor, and continuous normalized operator $1+W$. The symbol $R$ in the code denotes this division map, independent of the notation for a row integral. |
| `Bounds.symmetry`, `low`, `high` | Establish symmetry of $A$ and quadratic form bounds from $1/24$ to $4$ using the integral model. |
| `interp`, `smooth` | Prove $\|TRJx-ATx\|\le \|Tx\|/40$ and $\|RJx-x\|\le32\|Tx\|$ on all interpolants. |
| `reconstruct`, `weight`, `scale`, `unscale` | Verify operator bounds $24$ and $4$ on $T$ and $TR$, and both norm comparisons for $R$ with factor $10$. |
| `LocalData` | Establish the initial residual bound $10^{-48}$, identify $J$ as the exact Fréchet derivative at the seed, verify differentiability twice and bound the second derivative by $10^6$ throughout the closed ball. |
| `Allowed` | Verify the actual defect or the per-step deviations from the ideal Richardson updates. A solver's projected residual alone does not establish this condition. |

The formal result does not yet apply these hypotheses to the archived rational profiles. It does not bound interpolation error between nodes for the candidate solutions, justify the entropy certificate or associate any digits to the combinatorial constant. It makes no claim that a particular executable will meet the hypotheses.

The finite-dimensional assumption matters for surjectivity. Injectivity alone on an infinite-dimensional normed space would not justify that step. The final target includes this assumption explicitly. A nonzero residual cannot pass the mixed test with a zero correction, by `idle_iff`. The concrete test `mutation` proves that removing the relative test changes acceptance at level one for $b=10^{-52}$ and that zero residual still passes. The model `identity_model` witnesses consistency of the linear assumptions for $E=F=\mathbb R$. It is a control case and does not model the nonlinear queen equations.

## Reproduction

Use Lean 4.37.1 and the Mathlib revision in [lake-manifest.json](lake-manifest.json), pinned at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. With the pinned dependencies prepared, run the following in this directory.

```sh
lake env bash build.sh
```

With a prepared environment providing those Lean and Mathlib paths directly, run `bash build.sh`. The script builds in a temporary directory, checks both modules explicitly and checks the axiom reports. No network service is required for the proof checks after dependency preparation.

For a single import of Mathlib in a memory-limited environment, run `lake env python3 -B onepass.py` or `python3 -B onepass.py` with that environment already active. The script combines the target and proof sections in a temporary module. It checks the source-line multiset, prints hashes of the two modules and the combined source, invokes Lean, and requires all 22 standard axiom reports. The combining script is a convenience for development. Use the separate-module check for a release.

Two local runs on the same sources passed. The [combined check](evidence/combined.log) ran `python3 -B onepass.py`. The [separate-module replay](evidence/replay.log) ran `bash build.sh` in a fresh directory, with no prior local proof objects. The source digests, elaborated declarations and all 22 axiom reports agree, with only `propext`, `Classical.choice` and `Quot.sound`. The runs used Lean directly via PATH and LEAN_PATH, with the same compiler and Mathlib cache. The Lake project is provided for dependency preparation and was not fetched from scratch. They did not rebuild the Lean compiler or Mathlib. There is no assertion of an independent kernel check, human review, public verification or formalization of the application-specific estimates.

## Origin

Gabriel Arellano directed the investigation and requested a reproducible procedure with a stopping rule. OpenAI systems developed this formalization from the analytic argument for the spectral method and reviewed its assumptions. The proofs reuse Mathlib's finite-dimensional linear algebra, mean-value bounds on convex sets, and Banach's fixed-point theorem. See [LICENSE](LICENSE) for Apache-2.0 terms on this Lean package.
