# The typical width of n-queens solutions

**30 December 2026 · Research note and reproducible evidence · Ordinary boards**

[Manuscript](width.pdf) · [Single-file pdfLaTeX source](width.tex) · [Technical audit](AUDIT.md) · [Lean 4 certificate](lean/README.md) · [Detailed contributions](CONTRIBUTIONS.md)

A uniform legal permutation typically requires one piece per four indices at even orders and four pieces per eleven indices at odd orders. Both limits hold in all eight orientations simultaneously. The representation uses one modular affine rule for each parity of the original index within each consecutive interval. The result concerns this representation alone.

## What is established

| Claim | Evidence | Scope |
|---|---|---|
| Mikhailovskii's Conjecture 3.4 fails at 11 | Proposition 2 and `Width11.refutation` | Lean checks the witness, both irreducibility hypotheses and the failure of every possible width-four representative. |
| No smaller failure exists | Proposition 2, final paragraph | Written proof. The separate exhaustive check at 9 gives 352 legal permutations and no violation. |
| Exact widths of an affine family, including 17 | Proposition 3 and the worked examples | Written proof and finite checks, including all 32 generalized products at order 16. |
| A restriction of macroscopic density ρ has probability at most exp(n log ρ + o(n)) | Theorem 4, pp. 5–7 | Assumes weak convergence of the allowed-cell measures to ρ times uniform area. It is an upper bound. |
| Typical widths and fixed-deviation tails | Theorem 1 and Lemma 5, pp. 1, 4–8 | Written proofs using Simkin's count and variational formula. No assumption of independent parities in legal placements. |

## Run the checks

From this directory, with Python 3.12 and no third-party packages, run

```sh
python3 -B check_width.py > width.new
diff -u check_width.txt width.new
python3 -B check_parity.py > parity.new
diff -u check_parity.txt parity.new
(cd lean && lean -DwarningAsError=true Width11.lean)
```

The differences should be empty. Use the Lean version indicated by [lean-toolchain](lean/lean-toolchain). The [Lean log](lean/verification.txt) includes two versions and the axiom lists. No Mathlib download is required. Compile [width.tex](width.tex) alone with pdfLaTeX, repeating until cross-references stabilize. There are no external graphics, bibliography files, network dependencies or shell-escape commands.

- [check_width.py](check_width.py) uses a bit-mask search for ordinary solutions. It compares all eight images by direct enumeration of affine coefficient pairs with shortest-path minimization, and by a scan of modular differences. Its [output](check_width.txt) gives the distributions in Section 4. The rank tests change the independent variable and are a separate sensitivity check.
- [check_parity.py](check_parity.py) checks every binary word of lengths 1 through 15 against both a partition recurrence and the distribution of independent lengths. It then checks the long-piece inequality, erasure and recovery of forced endpoints and numerical summaries on all odd boards from 5 through 13. The [output](check_parity.txt) reports sums over solutions, the largest parity class and the number of parity words observed. Divide a sum by the count and then by n for the corresponding normalized mean. These finite values do not estimate the asymptotic error term.

## Contributions, AI use and verification

Gabriel Arellano selected the problem, requested the probabilistic extension and the odd-order investigation, and called for testing the relevance of the previous row and column information results. OpenAI systems generated the mathematical developments, proof text, programs, formalization and audits. Simkin's variational enumeration is the external mathematical input. The marker method comes from the earlier project paper. The [contribution record](CONTRIBUTIONS.md) separates the earlier and current steps. Arellano reports that no part of this contribution has been checked and understood by a human.

## Source package and reuse

The [Hexagon archive](queens-width-hexagon.zip) contains the manuscript as `main.tex` and the Lean file, toolchain pin and both Python programs under `anc/`. To rebuild the archive and compile the manuscript in isolation, run the following command at the repository root with an unused output directory.

```sh
python3 tools/package_hexagon.py --paper width --output /tmp/queens-width
```

The paper, source and accompanying original materials in this directory are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please retain the distinction between project direction and AI-generated mathematics when attributing this work. External works keep their own terms.
