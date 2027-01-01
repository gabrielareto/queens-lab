# Two finite bounds for conditional prediction lists

Over rational finite lists, the retained mass of a list of size m is bounded by the mass of an exceptional set plus m times an outside atom bound. A complementary threshold selection has an exact failure identity and a size inequality.

## Compared statements

- `Queens.MaskLists.list_bound` — Corollary 1, upper bound. Outside the exceptional set each listed atom costs at most u, so at most m such atoms contribute m·u.
- `Queens.MaskLists.short_list` — Corollary 1, selection. Retain all atoms at least u. Their number times u is at most one and the omitted mass equals the mass strictly below u.

## Scope

List sums count repeated entries. The first theorem normalizes nonnegative axis weights, without requiring each output law to be normalized. The second normalizes each nonnegative output law, without assumptions on axis weights or positivity of the threshold. Inverting the size estimate needs a positive threshold. These statements do not derive information concentration, a queen model or an asymptotic list rate.

## Sources and changes

[Mathematical source](https://hexagonmath.org/2612.11677v1) · [Pinned Lean source](https://github.com/gabrielareto/queens-lab/tree/3d292a86cfcce0024d413aa1a8563b056591ce6a/lean)

Separated both rational list statements from the coverage induction.

This is an isolated source port of a selected development. It contains the proof code directly. Each comparison hole is confined to Challenge.lean. The solution uses no conjecture import. For reproduction on a clean trusted checkout use `lake build` and then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. The allowed axioms are propext, Quot.sound and Classical.choice. No novelty or independent human verification is claimed.

## Credit and rights

Gabriel Arellano — Question about the cost of listing masks and extension beyond colour. OpenAI systems developed the mathematical arguments, Lean code and checks under human research direction. This adaptation was prepared by Codex. Individual historical model builds and total cost are unknown. Source relationships and prior credits are in `formalization.yaml`.

**CC-BY-4.0**. See LICENSE at the root of this snapshot. Earlier source licenses and credits are preserved.

Human role: project authorship, research direction and maintenance. The proof and its alignment checks were developed using AI. No personal human verification or understanding of the proofs is claimed.
