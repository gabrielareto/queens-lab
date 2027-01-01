# Vertex denominators beyond golden parallelograms and twisted Fibonacci spirals

Four exact vertex denominators exceed the bounds for the specified golden and twisted patterns. Bisection gives denominators 2^r in two infinite trident families, exceeding the corresponding numerical Fibonacci predictions.

## Compared statements

- `RiderVertices.IsVertex.unitBoard` — Normalization gives a unique solution with the stated exact denominator on the unit board over each ordered field.
- `RiderVertices.span_bound` — A common integral span bound for a similar array bounds the exact denominator under integer rigidity.
- `RiderVertices.candidate_of_unit` — Uniqueness on the unit board and the exact denominator imply the necessary competitor conditions.
- `RiderVertices.golden_bound` — A bound for every allowed golden image bounds each golden candidate.
- `RiderVertices.trident_gap` — Theorem 1. The seven-point trident witness has denominator 8, exceeding the golden upper bound 7.
- `RiderVertices.semiqueen_gap` — Theorem 1. At ten points the semiqueen witness has denominator 9, exceeding 8.
- `RiderVertices.semiqueen12_gap` — Theorem 1. At twelve points the semiqueen witness has denominator 14, exceeding 13.
- `RiderVertices.rider_gap` — Theorem 1. The four-point rider witness has denominator 8, exceeding the twisted upper bound 7.
- `RiderVertices.odd_counterexamples` — Theorem 2. At 2r + 1 points, r ≥ 3, the bisection denominator 2^r exceeds the numerical prediction.
- `RiderVertices.even_counterexamples` — Theorem 2. At 2r + 2 points, r ≥ 4, the bisection denominator 2^r exceeds the numerical prediction.

## Scope

Normalized vertices are over ordered fields. Competitors may have repeated points. The integer rigidity condition is necessary only. The six golden maps and 24 orders use the indicated labels. The infinite comparisons concern numerical predictions only. Identification with the literature, exact maxima, periods and priority are outside the comparison.

## Provenance and reproduction

[Hexagon submission 2701.00808](https://hexagonmath.org/2701.00808v1). [Background source](https://arxiv.org/abs/1807.04741v1), Sections 2, 5 and 6. Conjectures 5.5, 5.8, 5.10 and 6.7.

Port of the project sources identified by the pre-port file hashes in README.md from Lean 4.28.0 to 4.37.1 with Std. The proof modules are combined, and the Challenge repeats definitions and theorem statements without proof bodies. Shared provenance permits mechanical comparison but is not independent specification discovery. Two redundant dsimp steps were removed after the port.

Run `lake build` then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. Only Challenge has placeholders.

Gabriel Arellano directed the counterexample search, set the review and verification requirements and selected the publication route. OpenAI systems produced the mathematics, formal proofs, text and checks. No human checking and understanding of any mathematical contribution is claimed. CC BY 4.0. See the root LICENSE.

### Input file fingerprints before porting

- Conclusion.lean `e0c88ca776e98346392fbc6b7273265c3075c378219e98788e7361595c18f549`
- Halving.lean `99c609a4425c211a6be17aa5a6643ff1d38d5aab10bf15e34a725ee7b9a6b1b9`
- Patterns.lean `c8dd45146e887f23023489cbf8e727a499ec318b6d75b5efaa14814169a60bb7`
- Scaling.lean `334833fe2a6234eb399a2ad0e2a7342b5e4be34fc9c5810be795f355604cf2a1`
- Vertices.lean `11486002ab8bbc7cbc696dc8c4ab4e3acba2a0aff8a654a728cf698e371d0ab1`
