# A linear gap in a proposed bound for rectangular queen domination

On ordinary m by 2m boards one independent dominating placement meets both a finite bound and a bound with leading coefficient 11/12. For m ≥ 693 it beats the proposed lower bound. A linear saving holds on closed interior ranges of aspect ratios.

## Compared statements

- `BoardCheck.eight` — The known eight-queen independent witness on the 10 by 20 board violates the proposed bound.
- `BoardCheck.family` — Every positive t coprime to six gives 14t independent dominating queens on a 15t by 30t board.
- `BoardCheck.shift_and_trim` — The shifted construction survives trimming under the displayed dimension and margin conditions.
- `BoardCheck.gap` — The deficit below the proposed bound on double boards is unbounded.
- `BoardCheck.all_m` — The finite upper estimate 61k ≤ 56m + 3402 holds for double boards.
- `BoardCheck.all_large` — All double boards with m ≥ 693 admit fewer than m − 1 queens.
- `BoardCheck.finite_iteration` — At every depth d the error in 12k ≤ 11m plus error is at most 672 times 23^d plus three times the integer quotient of m by 23^d.
- `BoardCheck.asymptotic_bound` — For positive z with m ≤ z² the excess of 12k over 11m is at most 741z.
- `BoardCheck.aspect_ratios` — The rectangular bound holds under the explicit strict margin.
- `BoardCheck.uniform_gap` — For each positive integer R, the two aspect inequalities imply a saving of at least m/(24R) for sufficiently large m.
- `BoardCheck.forget_independence` — Independent domination implies ordinary domination.
- `BoardCheck.proposed_bound_false` — The universal proposed lower bound for ordinary domination fails.
- `BoardCheck.both` — Theorem 1. A common witness satisfies both bounds and the strict improvement from 693.
- `BoardCheck.seventy` — Seventy queens on a 75 by 150 board beat the proposed 74.

## Scope

Cells are distinct and bounded, with closed domination and no wraparound. The proposed lower bound is refuted on a subdomain where natural subtraction agrees with integer subtraction. The uniform estimate uses integer margins. No optimality, minimal size or external lower bound is certified. The eight-queen witness was previously known.

## Provenance and reproduction

[Hexagon submission 2701.00807](https://hexagonmath.org/2701.00807v1). [Background source](https://doi.org/10.37236/6026), Question 3, second part, p. 15. The eight-queen example comes from the online appendix, table 10 by 18, solution 430 with two added columns.

Port of the project sources identified by the pre-port file hashes in README.md from Lean 4.28.0 to 4.37.1 with Std. The proof modules are combined, and the Challenge repeats definitions and theorem statements without proof bodies. Shared provenance permits mechanical comparison but is not independent specification discovery.

Run `lake build` then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. Only Challenge has placeholders.

Gabriel Arellano chose the problem and its infinite family, requested adversarial review and proposed Lean verification. OpenAI systems produced the mathematics, formal proofs, text and checks. No human checking and understanding of any mathematical contribution is claimed. CC BY 4.0. See the root LICENSE.

### Input file fingerprints before porting

- Check.lean `07c6db7efd6d620dbff9245d20b62e6d6e55eb44ab5e32e663a6674ec43dc784`
- Iteration.lean `68bb4375fe7cfffa458d74d2e1343335f99ed25c0992fece20e31ff086294b5d`
- Rectangles.lean `adeba63ac19394d3bb450a0d0cd19cd6ac78e63ba6086b065e2d601823e207bc`
- Release.lean `a141195375ebc7691bd5e0a1df78801941c823367299dac8f3c2ed4bb0b8a30d`
