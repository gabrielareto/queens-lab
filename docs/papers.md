# Queen coverage and information in random placements

Both papers are published on Hexagon with Gabriel Arellano as project contributor under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Both disclosures specify primarily AI-generated text and no parts checked and understood by a human. Publication does not establish mathematical correctness. The [earlier general theorem](https://hexagonmath.org/2612.08609v1) has its own record.

| Manuscript | Read and inspect | Source package | Checks |
|---|---|---|---|
| [Optimal and near-optimal covers by five and six queens](https://hexagonmath.org/2612.11675v1) · 2612.11675v1 | [8 pages](../results/bands/bands.pdf) · [TeX](../results/bands/bands.tex) | [queen-covers-hexagon.zip](../results/bands/queen-covers-hexagon.zip) | [Search and hypotheses](../results/bands/README.md) · [CSV](../results/bands/second_check.csv) |
| [Row and column information in random queen placements](https://hexagonmath.org/2612.11677v1) · 2612.11677v1 | [12 pages](https://hexagonmath.org/pdf/2612.11677v1) · [TeX](../results/signals/signals.tex) | [Hexagon source files](https://hexagonmath.org/src/2612.11677v1/files) | [Proof map and scope](../results/signals/README.md) · [Finite tests](../results/signals/verify.py) |

The two PDFs link to [this fixed evidence revision](https://github.com/gabrielareto/queens-lab/tree/db22a53360a2f74380dd8644102a1102e18f3d2c). [Contributions](../CONTRIBUTIONS.md#two-follow-up-papers) appear in each manuscript on the last page. [Formal review](../lean/pair-review.md) explains the explicit hypotheses, unformalized steps, six kernel checks and extra sandbox limitation.

## Which version to use

Coverage used the original source. The information paper used a revision called R1 for its **first** Hexagon version. Both deposits were received on 29 December 2026 UTC, already 30 December in Madrid. The date on the information manuscript follows Madrid time.

In the proof of Lemma 2 at full occupancy, an unspecified weight between zero and $1/n$ could overload a shorter diagonal. The [published proof](https://hexagonmath.org/pdf/2612.11677v1#page=3) uses $1/n^2$. A shorter diagonal begins at load at most $1-1/n$ and gains at most $(n-1)/n^2$, hence its load is at most $1-1/n^2$. The longest two lose load. The theorem statements are unchanged. The [draft files](../results/signals/archive/2026-12-29/README.md) are historical.

The submission check compared the text and link destinations of all 20 preview pages with their local builds. Each ZIP retrieved after submission matched the corresponding upload. The TeX hashes below identify the source in each ZIP. Container and rendered PDF hashes refer to specific builds and can differ with the software and platform.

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

## Rebuild the published sources

Run at repository root with Python 3.10+, C++17 and pdfLaTeX. Use a fresh output directory. The old default remains the linear-threshold paper.

```sh
python3 -B tools/check.py --full
python3 tools/package_hexagon.py --paper bands --output /tmp/queens-papers
python3 tools/package_hexagon.py --paper signals --output /tmp/queens-papers
```

The [packager](../tools/package_hexagon.py) checks for a single main.tex, verifies byte equality with the source, extracts in an empty directory, runs pdfLaTeX three times with shell escape disabled and rejects warnings and overfull boxes. These two previews were also rendered page by page and checked for missing references. PDF bytes can vary by installation. For Lean use the [separate instructions](../lean/pair-review.md#reproduction).

| File | SHA-256 from the deposit build |
|---|---|
| Coverage source | `863824d8c70e039c32b92f81a61af9c0ffa02f628435eea528aa9741b327b9de` |
| Coverage ZIP | `7ee796b42ea1981f4e2320a979f56b58b61983894d9ea2c6ca1a37f0743a360a` |
| Coverage PDF | `6c8df1651c797712af1433611ad79610ddce616b028c2dd441c7ee7331b46080` |
| Information source (R1) | `883b5a7804a73fd982785a886c19293a4e0aea7cb105440924cd3b2c515ad1bf` |
| Information ZIP (R1) | `5d317b5850f5d467d3f0002243182b3097407c54408503445fda93af2c2e3148` |
| Information local PDF (R1) | `97ff6d331efae41b97b1900e25a957eddcd1dda0b9710b4bd8fe7b0b14de3e5c` |

For the information paper the build emits `queen-information-r1-hexagon.zip` and `queen-information-r1.pdf`. Compare the extracted `main.tex` with [the published source](https://hexagonmath.org/api/v1/works/2612.11677v1/source?path=main.tex). The [29 December draft build](https://github.com/gabrielareto/queens-lab/blob/8d8ef16fccbd5a3d02ae98feb39b0a6bb2095d57/docs/papers.md) has different hashes.
