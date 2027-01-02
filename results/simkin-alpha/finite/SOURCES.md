# Provenance and proof map

Paths in this directory are modules in the current snapshot. The upstream proof and reduction sources are Apache-2.0. See the repository LICENSE and NOTICE. Changes include selecting the relevant sections, editing imports and namespaces, exposing definitions, removing unused targets, and adapting the Lean proofs to Mathlib v4.37.1. Original line ranges below are inclusive and precede the module split.

| Local modules | Mathematical role and source |
|---|---|
| Foundation, Base | [R3.H2 by @gabrielareto](https://github.com/lefttosolve2/open-math-agents/blob/6aed36b010afe9c13f908f95a46260a37350fc21/proofs/Green97.green_97.variants.simkin.R3.H2.lean), lines 88–13417. Full-board fits, deletion, determinant estimate. Split before PartPlan. The count was credited to @Dugongue with Claude Code. |
| Profile | Same R3.H2, lines 13419–13750 and 13774–13808. Comparison against a fixed finite profile. |
| Lift | [A000170 by @gabrielareto](https://github.com/lefttosolve2/open-math-agents/blob/65b75daeed14ce2424f0cb5ac9b087a19aa6dd02/proofs/oeis-a000170.lean), lines 7544–7919, 7924–7946, 13901–13930, 13932–13936 and 14229–14587. Omit the repeated reduced objective. |
| Lower, Endpoints | New composition. Control the amplified deficit along doublings from each starting order. Use an order-four witness and the infimum over all profiles. Retain the lower gain before passing to the count. |
| Entropy | The [Formal Conjectures Authors, Green problem 97](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/97.lean) supplied the injectivity convention. The comparison of counts is from H2. Adapted [R3.H1 by @bigdegenenergy](https://github.com/lefttosolve2/open-math-agents/blob/6aed36b010afe9c13f908f95a46260a37350fc21/proofs/Green97.green_97.variants.simkin.R3.H1.lean) to the local cost set. |
| SimkinBound | roots_of_cost adapted from [R3 by @bigdegenenergy](https://github.com/lefttosolve2/open-math-agents/blob/6aed36b010afe9c13f908f95a46260a37350fc21/reductions/Green97.green_97.variants.simkin.R3.lean). Identify the unique rate here using the finite infimum and transfer the lower estimate. |
| Price, Approx | Reflection follows PartFitSymmetry. Prove the exact cost and minimality of the fitted board. Amplify the rescaled excess to improve the quadratic error estimate. |
| RationalGrid, AnyTolerance, Audit | Explicit rational enumeration and tolerances for the uniquely characterized limit. The audit uses an ordinary permutation with the absolute-distance exclusion. |
| Cert, Transport | Analytic inequalities, a conditional transport of real-valued bounds to an infimum, and a decimal calculation. These files supply no concrete integral evaluations. |
| Board, Target, MatrixFix, DiagFix, Comparison, Reduction | Trial correction on the finite board. Relate a fixed price band to the unique ordinary rate using Audit and Approx. |
| RationalBoard, LogSeries, Factor, Table129, Sampling, Value, Profile129, Fold, Check129 | Concrete dyadic witness. Rational tests and the conditional prefix theorem. |
| Totals129, DgTight, RgControl | Arithmetic on the full-degree totals, diagonal multiplicity, and a small execution control. |
| RuleData, Rule, RuleNodes, GridBatch, Rules129, MomentError, Quadrature | Integer tests on 294 rational nodes and bounds on the polynomial quadratures. |
| Local, Window, Continuity, Fiber, Three | Remove two pointwise tests by propagating residuals on a finite window, including seam and support effects. |
| SumPower, InnerSum, Panel, Paired, PriceFold, LocalTransfer | Transfer shifted polynomial sums, handle padding, and aggregate the local error allowances on the actual board. |
| Pieces129, Lines, Compression, Compact129 | Checked per-piece arithmetic and reduction of the line sums to local polynomial tests. |
| LogIndex, LogContact, LogModel, Handoff129, Guards129 | Physical coordinates, error via a derivative residual, conditional prefix implication and negative controls. |
| IntData, AnchorData, LocalTest, Bundle | Fixed-point integer checks for a pair of orientations of each logarithmic piece. |
| IntLemma, Anchor, IntegralCert, Packing, Evaluation, Elementary, ReflectCert | Integer-to-real bounds, reflection and polynomial identities via signed evaluation. |
| LogSound, generated LogBatch and LogTables, LogDone, LogMeans | Both finite logarithmic means and the remaining implication to the 129 digits. The generated inputs come from [make_log.py](make_log.py). See [scope](LOG-VERIFICATION.md). |

The earlier [A000170 snapshot](https://github.com/gabrielareto/green97/tree/f184acb85421e8db7a46a22ee437de60dd50412b/LTS) informed the compatibility fixes for matrix entries, transpose and ordered products. This snapshot adds an explicit import for continuity of x log x, updates the finite sum continuity lemma and exposes the diagonal mass identity used in the fitted data. The build may issue deprecation and style warnings. No upstream review is implied for these adaptations.

## Verification boundary

Gabriel Arellano directed the investigation. OpenAI systems adapted prior work, developed the new proofs and checked the targets. The rate in Audit and the infimum in Transport are different Lean objects. See the [scope of verification](../README.md) for missing steps. No human mathematical check or independent build of the dependencies is claimed.
