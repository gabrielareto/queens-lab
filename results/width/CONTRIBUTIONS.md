# Contributions, AI use and verification

**The typical width of n-queens solutions** · 30 December 2026 · [Manuscript, p. 9](width.pdf) · [Audit](AUDIT.md)

## How the project reached the question

Gabriel Arellano’s 2017 drafts distinguish drawing squares independently with replacement from conditioning on a successful placement. Coincidences count as failures. One draft asks for the distribution of threatened cells after an already legal pair. His 2020 R work tests attacks by equality of the row, column, difference or sum and explores dependence between attacks. This documents the origins of the probabilistic programme. The present law is uniform over complete legal permutations. The early frame calculations supply no estimate in this proof.

The closer connection is documented in [Queens Lab’s earlier record](https://github.com/gabrielareto/queens-lab/blob/8d8ef16fccbd5a3d02ae98feb39b0a6bb2095d57/CONTRIBUTIONS.md#two-follow-up-papers) and in [Row and column information in random queen placements, p. 12](https://hexagonmath.org/pdf/2612.11677v1). Arellano asked what method Peter Allen Webb’s computations shared. After the [separation by square colour](https://github.com/peterallenwebb/pnqueens/tree/c08604b11509720f0cbb64d7e554c645127f8284) was identified, he asked whether it exemplified a more general property. He requested a test through full occupancy and scrutiny of the cost of enumerating patterns. OpenAI systems formulated and developed the earlier mathematical list bounds and exposure argument.

At a known row i, knowing the square colour (i+j) mod 2 is equivalent to knowing the parity of the column j. The new paper needs an upper bound on the probability of exceptional sets of such words under the legal law. It adapts the unused-diagonal markers and proves its own restriction theorem. [Section 7](width.pdf) and the [audit](AUDIT.md) explain two alternative deductions from the earlier work. Neither the parallel research on coefficients nor a theorem about the Green problem is a premise.

## Who did what in this investigation

| Stage | Participant and evidence | Consequence |
|---|---|---|
| Definition and question | Dmitrii Mikhailovskii, [2018 preprint](https://arxiv.org/abs/1805.07329v1), Definitions 1.3–1.5, 2.1–2.2, 3.1 and 3.3 and Conjecture 3.4 | Supplies the precise representation and the assertion being refuted. |
| Selection and direction | Gabriel Arellano, earlier project record and current research brief | Selected the source, identified the question as relevant to the broader queens project, requested a general probabilistic investigation, emphasized the unresolved odd case and required a comparison with row and column information. |
| Initial technical work | OpenAI systems, preceding project record and attribution in the brief | Proposed the order-17 slope-five witness, inversion and parity argument, initial width calculations, description count, even limit and independent-bit prediction. The prediction entered this investigation as a hypothesis. |
| Audit and finite results | OpenAI systems in this revision, Proposition 2 and the two finite implementations | Rechecked the starting claims, found the order-11 example, proved minimality using the order-9 reduction, compared alternate conventions, and checked a second order-17 example that survives a change to ranks. |
| Explicit family | OpenAI systems in this revision, Proposition 3 | Developed the wrap count and paired-gap argument, giving exact widths and examples approaching the worst possible odd ratio. |
| Counting input | Michael Simkin, [arXiv:2107.13460v3](https://arxiv.org/abs/2107.13460v3) | Supplies the leading count and the variational characterization at full density. Neither is claimed here. |
| Entropy method | Random-order arguments in [Luria](https://arxiv.org/abs/1705.05225v2) and Simkin, plus unused-line markers in [the earlier project paper](https://hexagonmath.org/pdf/2612.11677v1), Section 4 | Provide a way to control the number of placements after imposing microscopic restrictions. The earlier project credits OpenAI systems for its mathematical development. |
| Odd limit | OpenAI systems in this revision, Theorem 4, Lemma 5 and the completion of Theorem 1 | Derived the continuous-weight restriction bound, audited the separate route through the earlier information results, justified independent comparisons in the auxiliary model, proved greedy optimality and controlled long pieces by reconstructing omitted values. |
| Verification and writing | OpenAI systems via Codex, with Python and Lean 4 | Produced the computational evidence, checked the formal finite proof, reviewed the mathematical interfaces, wrote the paper, built the PDF and checked the rendering. These reviews used AI systems within the same project. They do not establish independent human review. |

## Evidence and limits

The reconstruction used the 2017 drafts and 2020 R code, the [dated early-work record](https://github.com/gabrielareto/green97/blob/ccdf9a42c758e86ef6efbc7f0437ce7c2634e328/CONTRIBUTIONS.md#early-work), the linked public project sources, summaries of earlier project discussions, a dated computation record, the research brief and Arellano’s statement about human review. The earlier computation record documents the order-17 example, its widths and the counting idea. The brief explicitly credits the initial 4/11 prediction to OpenAI systems. The available record is incomplete at the level of individual exchanges. It supports the division of work above without establishing priority.

OpenAI ChatGPT via Codex (GPT-6, including parallel AI checks) produced the present technical work. The task was to test the finite and asymptotic claims from first principles, investigate the unresolved odd case, check earlier results for applicability and supply reproducible evidence. See [timings](replay.txt) and the [Lean record](lean/verification.txt). Earlier exact model snapshots, total compute, hardware allocation and cost are unknown.

Gabriel Arellano is credited as project contributor. He reports that no part of this contribution has been checked and understood by a human. No human proof authorship is claimed. Lean verifies the finite order-11 refutation under the stated definitions. The correspondence with the source, minimality and the asymptotic results remain matters for mathematical review.
