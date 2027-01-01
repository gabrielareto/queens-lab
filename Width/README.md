# Order eleven is the first failure of the four-piece queens conjecture

An ordinary order-eleven placement has width exactly five in every orientation. The two irreducibility conditions hold and no generator of the example has width at most four. Each smaller order greater than three admits a generating family of width at most four. This gives the least failure of the stated version of Mikhailovskii’s Conjecture 3.4.

## Compared statements

- `Width11.exact_width` — Proposition 2. All eight orientations of the specified witness are legal, generate it and have least width five.
- `Width11.counterexample` — Proposition 2. Orders 10 and 11 are irreducible, the witness is legal and every generator of it fails the four-piece bound.
- `Width11.refutation` — Proposition 2. The quantified four-piece conjecture fails.
- `WidthMinimum.smaller` — Proposition 2, new proof. Each order 4 through 10 admits a generating family with width at most four.
- `WidthMinimum.leastFailure` — Proposition 2, new proof. Eleven is the least failing order greater than three.

## Scope

The domain tested for minimality starts at n = 4. Composition uses a common outer board. Generation permits reflections and interchange of the two axes. The affine equation restores one-based coordinates and uses independent coefficients by interval and parity. There is no statement on the limiting width distribution.

## Sources and changes

[Mathematical source](https://hexagonmath.org/2612.12073v1) · [Pinned Lean source](https://github.com/gabrielareto/queens-lab/tree/3d292a86cfcce0024d413aa1a8563b056591ce6a/results/width/lean)

[Minimality extension for the submitted revision 2612.12073v2](https://github.com/gabrielareto/queens-lab/tree/4f904f0a19a7cb3489fd2b236cb9edd0526fb5d4/results/width/lean).

Replaced the automatic proof of the reflection index bound by an explicit order term, keeping the value fixed. Added proofs for all smaller orders 4–10 and least failure, extending the original three declarations.

This is an isolated source port of a selected development. It contains the proof code directly. Each comparison hole is confined to Challenge.lean. The solution uses no conjecture import. For reproduction on a clean trusted checkout use `lake build` and then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. The allowed axioms are propext, Quot.sound and Classical.choice. No novelty or independent human verification is claimed.

## Credit and rights

Gabriel Arellano — Selection of the conjecture and the parity question. OpenAI systems developed the mathematical arguments, Lean code and checks under human research direction. This adaptation was prepared by Codex. Individual historical model builds and total cost are unknown. Source relationships and prior credits are in `formalization.yaml`.

**CC-BY-4.0**. See LICENSE at the root of this snapshot. Earlier source licenses and credits are preserved.

Human role: project authorship, research direction and maintenance. The proof and its alignment checks were developed using AI. No personal human verification or understanding of the proofs is claimed.
