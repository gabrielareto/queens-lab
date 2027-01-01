# Linear cutoffs for maximum and near-maximum queen coverage

On the ordinary board, the least cutoffs for nonattack and two-step stability of placements within t of the maximum have explicit linear bounds for every q ≥ 2 and t ≥ 0. Above the stated cutoff each exact deficit through t is preserved in fixed centered coordinates. The independent maximum also has an eventual exact two-step increment.

## Compared statements

- `Verified.bounds` — Theorem 1. The first cutoff lies between q + floor(t/3) + 1 and 14(q−1)+3+t. The second lies between the first and 33(q−1)+7+3t.
- `Verified.deficits` — Theorem 1. For n ≥ 33(q−1)+7+3t the maximum rises by 8q at n+2 and each labeled exact-deficit family through t is unchanged.
- `Verified.columns` — Independent maximum corollary. For n ≥ 33q−26 the best nonattacking score rises by 8q at n+2.

## Scope

The eligible start must admit q distinct cells. Occupied cells count as covered. No enumeration of finite optima, least finite cutoffs for small q, parity-family classification, or isolation result is included.

## Sources and changes

[Mathematical source](https://hexagonmath.org/2612.08609v1) · [Pinned Lean source](https://github.com/gabrielareto/queens-lab/tree/3d292a86cfcce0024d413aa1a8563b056591ce6a/lean)

Inlined the complete direct combinatorial specification into the Challenge. Made the enumeration helpers public.

This is an isolated source port of a selected development. It contains the proof code directly. Each comparison hole is confined to Challenge.lean. The solution uses no conjecture import. For reproduction on a clean trusted checkout use `lake build` and then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. The allowed axioms are propext, Quot.sound and Classical.choice. No novelty or independent human verification is claimed.

## Credit and rights

Gabriel Arellano — Frame model, coverage questions and selection of the general theorem. OpenAI systems developed the mathematical arguments, Lean code and checks under human research direction. This adaptation was prepared by Codex. Individual historical model builds and total cost are unknown. Source relationships and prior credits are in `formalization.yaml`.

**CC-BY-4.0**. See LICENSE at the root of this snapshot. Earlier source licenses and credits are preserved.

Human role: project authorship, research direction and maintenance. The proof and its alignment checks were developed using AI. No personal human verification or understanding of the proofs is claimed.
