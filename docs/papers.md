# Queen coverage and information in random placements

**Prepared 29 December 2026.** The two sources are self-contained and have different mathematical aims. This page records the builds. The [earlier general theorem](https://hexagonmath.org/2612.08609v1) has its own record. A GitHub package does not establish a Hexagon deposit or an independent review.

| Manuscript | Read and inspect | Single source for upload | Checks |
|---|---|---|---|
| Optimal and near-optimal covers by five and six queens | [8 pages](../results/bands/bands.pdf) · [TeX](../results/bands/bands.tex) | [queen-covers-hexagon.zip](../results/bands/queen-covers-hexagon.zip) | [Search and hypotheses](../results/bands/README.md) · [CSV](../results/bands/second_check.csv) |
| Row and column information in random queen placements | [12 pages](../results/signals/signals.pdf) · [TeX](../results/signals/signals.tex) | [queen-information-hexagon.zip](../results/signals/queen-information-hexagon.zip) | [Proof map and scope](../results/signals/README.md) · [Finite tests](../results/signals/verify.py) |

The two PDFs link to [this fixed evidence revision](https://github.com/gabrielareto/queens-lab/tree/db22a53360a2f74380dd8644102a1102e18f3d2c). [Contributions](../CONTRIBUTIONS.md#two-follow-up-papers) appear in each manuscript on the last page. [Formal review](../lean/pair-review.md) explains the explicit hypotheses, unformalized steps, six kernel checks and extra sandbox limitation.

## What to check first

### Five and six queens

* Distinguish winning, winning with a permanent set of coordinates and stabilization of the entire family two sides apart. Compare [Agrawal, Jahagirdar, Kant and Larsson, arXiv:2508.02545v2, p. 16](https://arxiv.org/pdf/2508.02545v2#page=16) with Sections 2–3. The ten extra placements at side 17 tie the old ones. On side 21 with six queens the old score is too small. The six-queen score 347 is already recorded in the earlier work. No claim to its discovery is made. Neither boundary issue affects the general existence results.
* Sections 4–6 give a test capable of rejecting the predicted scores. A higher score, no independent winner, a missing or surplus placement in either traversal, an attacking set at a required anchor or a coordinate outside the prescribed box would break the certificate. Both traversals used the same target scores and subadditivity of unions. A separate program counted uncovered cells directly. The full replay agreed on 14,762 sets across 78 boards. An additional six independent upper bounds enter the induction.
* The search is finite for these two fixed queen counts. The theorem includes least cutoffs for the first three levels and a gap in achievable vacancy counts. No comparable computation for growing numbers of queens is proposed. See the [sequence mapping](../SEQUENCES.md#coverage-levels-and-information) for the different domains of the counts.

### Row and column information

* [Webb’s algorithm](https://github.com/peterallenwebb/pnqueens/tree/c08604b11509720f0cbb64d7e554c645127f8284) motivates the checkerboard example. The main question is the smallest explicit list, conditional on known occupied axes, capturing a given fraction of the probability. Even optimal lists have a sharp first-order exponential cost. No lower bound is placed on algorithms that process many reports jointly.
* The ordinary-board proof needs the two-sided count at exponential scale. The fractional weights are auxiliary. Section 5 uses the endpoint in [Simkin, arXiv:2107.13460v3, Theorems 1.1 and 2.24](https://arxiv.org/abs/2107.13460v3) and counts paths away from saturation. The projection comparison and the near-full deletion estimate are essential. In Section 6.1 choose the row smoothing parameter **after** fixing the concentration exponent. One common smoothing parameter would leave an uncontrolled loss. Section 7 separately handles sparse draws.
* Section 8 tests a tempting stronger assertion, that linewise balance alone forces the maximal rate. The nonuniform limiting measure supplies a counterexample. Section 9 applies to other systems only under its shared-label restriction and matching count. [Bowtell and Keevash, Theorem 1.2](https://arxiv.org/abs/2109.08083) applies on the admissible torus sizes. Eberhard, Manners and Mrazović give the two different normalizations for [odd cyclic](https://arxiv.org/abs/1510.05987) and [typical random](https://arxiv.org/abs/2209.02180) Latin squares. In the first example divide the ordered-triple count by n factorial. For the second, sample the transversal after fixing a typical square.
* The finite checks exercise rational probability inequalities and weight comparisons. They cannot establish asymptotic concentration. Review Sections 3–7 as mathematical arguments. The proof claims neither an exact value for Q nor a relative asymptotic.

The prior work review compared the cited coverage families, independent-queen tables, queenon counts, random exposure bounds, colour splits, hypergraph matchings and transversals. Nearby results are credited in each bibliography. Priority is unresolved. The historical comparison to [A376732](https://oeis.org/A376732) comes from the earlier project record. The b-file was not independently retrieved again for this build. No external sequence is input to either proof.

## Rebuild and deposit

Run at repository root with Python 3.10+, C++17 and pdfLaTeX. Use a fresh output directory. The old default remains the linear-threshold paper.

```sh
python3 -B tools/check.py --full
python3 tools/package_hexagon.py --paper bands --output /tmp/queens-papers
python3 tools/package_hexagon.py --paper signals --output /tmp/queens-papers
```

The [packager](../tools/package_hexagon.py) checks for a single main.tex, verifies byte equality with the source, extracts in an empty directory, runs pdfLaTeX three times with shell escape disabled and rejects warnings and overfull boxes. These two previews were also rendered page by page and checked for missing references. PDF bytes can vary by installation. For Lean use the [separate instructions](../lean/pair-review.md#reproduction).

| File | SHA-256 from the 29 December build |
|---|---|
| Coverage source | `863824d8c70e039c32b92f81a61af9c0ffa02f628435eea528aa9741b327b9de` |
| Coverage ZIP | `7ee796b42ea1981f4e2320a979f56b58b61983894d9ea2c6ca1a37f0743a360a` |
| Coverage PDF | `6c8df1651c797712af1433611ad79610ddce616b028c2dd441c7ee7331b46080` |
| Information source | `0ee5c7cb3be2e23b7ef5a906e55155301f0dad6e3882b2f1aa8749885a2cbd3f` |
| Information ZIP | `659058647c7d6f9be72a28354ee0585d5c8b415dd945c8528c10f7549c231120` |
| Information PDF | `6dec3a0ebd8e17c11d7d298aed92b06aac5b919dffc2fb102ddbd821ac255b5e` |

For each [Hexagon submission](https://hexagonmath.org/submit) use the corresponding ZIP alone. Use the title and abstract on page 1, subject math.CO, and Gabriel Arellano as project contributor. The arguments, implementations and text are AI generated. Formal proofs cover selected statements only. Confirm the human review level separately for each work, the contributor’s judgment of the claims and citations, the rights and [distribution terms](https://hexagonmath.org/about). Compare the processed preview with the PDF before deposit. Preserve the final public version identifier separately from the evidence commit.
