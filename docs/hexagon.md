# Linear thresholds for maximum queen coverage

[Read the paper](../results/thresholds/thresholds.pdf) · [Single source](../results/thresholds/thresholds.tex) · [Formal specification](../lean/Specification.lean) · [Contributions](../CONTRIBUTIONS.md#coverage-thresholds) · [OEIS evidence](../SEQUENCES.md#evidence-for-future-coverage-updates)

**[Hexagon 2612.08609v1](https://hexagonmath.org/2612.08609v1).** The public record implies no independent human review or priority. See also the [two follow-up manuscripts](papers.md). The manuscript's proof and computation links point to [code revision 2078a106500d](https://github.com/gabrielareto/queens-lab/tree/2078a106500d9fb7b86c787f9bf7c21c63016a33/lean). That revision freezes the source of the checks, including the Lean solution. Use the manuscript linked above for the revised lower bound.

## What the result adds

Agrawal, Jahagirdar, Kant and Larsson, [*Thresholds of Queen covers*](https://arxiv.org/abs/2508.02545v2), arXiv:2508.02545v2, 6 August 2026, [Theorems 12 and 13](https://arxiv.org/pdf/2508.02545v2#page=8) give eventual nonattack and stabilization. Their [Section 8](https://arxiv.org/pdf/2508.02545v2#page=21) asks for growth rates. Theorem 1 gives linear order for both least cutoffs and extends this to all integral shortfalls t, with exact family equality at every deficit through t. This concerns maximum coverage. The general enumeration problem remains open here.

| Claim and location | Basis for confidence | Scope or possible failure |
|---|---|---|
| Least cutoffs, pp. 2–4 | [Lean targets](../lean/Targets.lean), perimeter, replacement and the forced attack | Feasible boards, distinct cells, occupied cells included. A separate count of occupied overlaps is needed if using attack-only multiplicities. |
| Gain and level sets, pp. 2–4 | The [transfer argument](../lean/Queens/Transfer.lean) confines old and new competitors. [Boundary tests](../results/thresholds/check_transitions.py) include a pair gaining 15 at side 5 and 16 at 7. | An old optimum retaining its score relative to other old placements does not rule out new competitors. |
| Odd/even criterion, pp. 4–5 | Analytic proof and [2,598 finite tests](../results/thresholds/check_parity.py) | A common translation for one class does not by itself give a common global optimum. Review the final minimization over classes. |
| First isolation, pp. 5–6 | Capacity and construction. [Check](../results/thresholds/check_transitions.py) includes 3 versus 4. | First appearance does not imply persistence. |
| Exact small cutoffs, pp. 6–8 | [Search](../results/thresholds/covers.py), [direct enumeration](../results/thresholds/direct.cpp), [second four-queen certificate](../results/thresholds/check_four_queens.py) | All 45 independently implemented comparisons are through side 16. Above 16 the full family calculation uses branch and bound and a tail argument. Only the unrestricted four-queen persistence question has the additional pair test. |
| Six queens, p. 9 | [Direct witness](../results/six-queens/check_witness.py) for 347 on side 21 | A single witness rules out 346 as the maximum there. Optimality and the later transition have a [separate record](../results/six-queens/README.md). |

The literature check covered the source, arXiv, Hexagon, the cited domination arguments and the relevant OEIS examples. In particular John King already described the four-queen pattern in [A374934](https://oeis.org/A374934). The manuscript tests minimality even with attacking competitors. The general perimeter argument is credited to Karandikar and Dutta and to Davies, with precise references on p. 10. The searches cannot establish priority or exclude concurrent work.

## Reproduce the checks

Use a clean checkout. For the source-specific tests, use Python 3.10 or later with assertions enabled and a C++17 compiler.

```sh
python3 tools/check.py
python3 results/thresholds/verify.py --full
python3 results/thresholds/check_four_queens.py
python3 results/thresholds/check_transitions.py
python3 results/six-queens/check_witness.py
```

These checks passed in this revision. The bounded tests reject a premature start at 10 and deliberately false bounds. The optional `python3 results/thresholds/check_core.py` checks fourteen selected arithmetic implications with Z3. The general argument does not enumerate placements. Extended checks fix the number of queens. The [Lean reproduction steps](../lean/README.md) include a clean build, axiom inspection, kernel replay and [six accepted comparator checks](../lean/comparator-report.json). The additional sandbox limitation is recorded there. The separate [whole-project export](../lean/check-report.json) also passed the six kernel checks. Both reports record that Lake’s additional sandbox was off. None of the auxiliary search code is formally verified. All formal artifacts and implementations have shared AI provenance.

## Build the upload

```sh
python3 tools/package_hexagon.py --output /tmp/queens-hexagon-preview
```

Choose an unused output directory. The [packager](../tools/package_hexagon.py) runs pdfLaTeX three times with shell escape disabled. It extracts the ZIP first and rejects unresolved references or overfull boxes. Standard LaTeX packages are listed in the source preamble. The output is the source ZIP and a local preview. The following SHA-256 values identify the release candidate built using Python 3.12.16 and pdfTeX 1.40.26. Compression or rendering may differ with another toolchain. The extracted source should agree byte for byte.

| File | SHA-256 |
|---|---|
| `main.tex` | `006c9f810a8b837e5694c901c6e3e25b23b3abb9420504fb70373e37786361c6` |
| `queens-thresholds-hexagon.zip` | `de06fc16ee4490bd6e4c33f7879e35db60102121721309f644c43e20cd223844` |
| `thresholds.pdf` | `677118cbdd85d8de7d9ac8d54d289a218036b42fe60490d36224f2f33ce0d438` |

For [Hexagon](https://hexagonmath.org/about), the ZIP contains exactly `main.tex`. The unmodified [source](../results/thresholds/thresholds.tex) also works as a single file. Keep the PDF, Lean code, scripts, correspondence, transcripts and OEIS files out of the upload. The manuscript links to external proof material. Use the abstract on page 1 and subject math.CO if requested. See p. 10 for detailed AI generation and contributor roles. Only a human contributor can state their own understanding, confirm their permissions, choose a distribution license and authorize a permanent deposit. This repository grants no additional license by preparing a package.
