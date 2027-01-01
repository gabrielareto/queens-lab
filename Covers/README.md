# Conditional propagation of the first three queen coverage levels

For q = 5 or 6 and n ≥ 48, six independent upper bounds and four full anchor assertions imply an exact maximum, localization and independence of all placements within two of it, and two-step stability at each deficit 0, 1 and 2.

## Compared statements

- `Queens.SixBands.sharp_tail` — §5. Under Bases and Anchors, all n ≥ 48 satisfy the anchor conclusion. The maxima are 20n + n mod 2 − 108 for five queens and 24n − 158 for six. Each of the three exact-deficit families persists in both directions.

## Scope

The six independent bounds use q = 2, 3, 4 and n = 15, 16. The four anchors use q = 5, 6 and n = 48, 49. Each anchor includes attainment, an unrestricted upper bound, independence and containment in the centered square [−5,5]² for all near-optimal placements. The ten finite hypotheses, earlier cutoffs and optimizer tables are outside this proof.

## Sources and changes

[Mathematical source](https://hexagonmath.org/2612.11675v1) · [Pinned Lean source](https://github.com/gabrielareto/queens-lab/tree/3d292a86cfcce0024d413aa1a8563b056591ce6a/lean)

Separated the transfer from the unrelated list estimates. Made the enumeration helpers public and included all needed board and scoring definitions in the Challenge.

This is an isolated source port of a selected development. It contains the proof code directly. Each comparison hole is confined to Challenge.lean. The solution uses no conjecture import. For reproduction on a clean trusted checkout use `lake build` and then `lake comparator --paranoid --json` on a supported Linux host with bubblewrap. The allowed axioms are propext, Quot.sound and Classical.choice. No novelty or independent human verification is claimed.

## Credit and rights

Gabriel Arellano — Choice of finite-to-infinite coverage problem. OpenAI systems developed the mathematical arguments, Lean code and checks under human research direction. This adaptation was prepared by Codex. Individual historical model builds and total cost are unknown. Source relationships and prior credits are in `formalization.yaml`.

**CC-BY-4.0**. See LICENSE at the root of this snapshot. Earlier source licenses and credits are preserved.

Human role: project authorship, research direction and maintenance. The proof and its alignment checks were developed using AI. No personal human verification or understanding of the proofs is claimed.
