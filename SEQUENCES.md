# Sequence index

Snapshot checked on 26 December 2026. A file named like a b-file here is a local candidate with two integer columns. An A-number identifies an existing OEIS entry. Inclusion here says nothing about acceptance of an update.

| OEIS | Quantity | Evidence in this repository | Data |
|---|---|---|---|
| [A250000](https://oeis.org/A250000) | Maximum common size of two peaceable armies | [Uniform lower bound](results/odd-queens/README.md) for all odd sides from $5\cdot10^{28}$ | No new table |
| [A308632](https://oeis.org/A308632) | Largest opponent against that common size | [Written corollary](results/odd-queens/README.md) via Davies, Proposition 5.1, in the same range. The all-sizes Lean target remains open. | No new table |
| [A348129](https://oeis.org/A348129) | $T(n,k)=Q(k,n)$, flattened at $n(n+1)/2+k$ | [Audit](results/placements/README.md) of 70 entries beyond index 65. The contiguous candidate stops at 77. | [0–77](results/placements/b348129.txt) · [checks on 66–135](results/placements/extension.csv) |
| [A359441](https://oeis.org/A359441) | Exponential rate $\alpha$ | [Interval computation, formal coverage and references](results/simkin-alpha/README.md) | [Computed endpoints](results/simkin-alpha/evidence/128.bounds) |
| [A374934](https://oeis.org/A374934) | $M_4(n)$ | [Proof](results/coverage/README.md), formula from 11 | [4–100](results/coverage/b374934.txt) |
| [A374935](https://oeis.org/A374935) | $M_5(n)$ | [Proof](results/coverage/README.md), formula from 13 | [5–100](results/coverage/b374935.txt) |
| [A374936](https://oeis.org/A374936) | $M_6(n)$ | [Proof and exception](results/six-queens/README.md), formula from 22 | [6–100](results/six-queens/b374936.txt) |
| [A376732](https://oeis.org/A376732) | Joint table of maximum coverage | [Existing b-file](https://oeis.org/A376732/b376732.txt) includes the three columns through 22. In particular index 216 already gives 347. | Compare the columns above. |
| [A000170](https://oeis.org/A000170) | $Q(n,n)$ | [Terminal insertion identity](results/vacancies/README.md) and [diagonal checks](results/placements/README.md) | No extension claimed. |

The individual coverage entries consulted ended at 18. Against the **joint** table, the additional range here begins at 23. The formulas also give every later side. The three columns share a common argument.

## Evidence for future coverage updates

| Target | Existing information and additional evidence | Limit |
|---|---|---|
| [A376732](https://oeis.org/A376732) | $T(n,q)=M_q(n)$ for feasible independent placements. For $q\ge2$ and $n\ge33q-26$, $T(n+2,q)=T(n,q)+8q$. [Theorem 1 and corollary, p. 2](results/thresholds/thresholds.pdf) · [Verified.columns](lean/Targets.lean). | Establishes an eventual recurrence. Initial values for both parities are still required. The index of $(n,q)$ is $n(n-1)/2+q$ with one-based columns. Never append partial rows to the triangle. |
| [A374934](https://oeis.org/A374934) | John King's [examples](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A374/A374934.seq) describe the knight pattern. The separate [four-queen check](results/thresholds/check_four_queens.py) and p. 8 prove $U_4(n)=M_4(n)=16n-72$ for every $n\ge11$. | The sharp side 11 uses finite checks. The Lean tail alone gives a sufficient side of 106 for the two-step recurrence. |
| [A000194](https://oeis.org/A000194) | $N_3(q)-1$ is the nearest integer to $\sqrt{q-1}$ for $q\ge2$. [Proposition 5 and proof, pp. 5–6](results/thresholds/thresholds.pdf). | Interpretation with a shifted index, no additional sequence terms. No eventual monotonicity of isolation is assumed. |

These are research cross-references. Recheck the live records, indexing and current [AI policy](https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions) before any submission. Understanding, personal verification and editorial wording remain with the human contributor. The relevant [technical record](CONTRIBUTIONS.md#coverage-thresholds) describes exactly what was AI-generated. No submission is recorded here.

## Related results with different indexing

The [four thresholds](results/thresholds/README.md) are functions of the **number of queens**. The [small table](results/thresholds/thresholds.csv) has one row per queen count. The [board records](results/thresholds/boards.csv) allow attacks, whereas the three OEIS columns above require independence. In particular A374934 concerns the optimal score. The coincidence of its linear formula's starting side with the persistence threshold 11 requires separate proofs. Neither table is presented as an OEIS extension here.

[First three vacancy frequencies for six queens](results/vacancies/frequencies.csv) are indexed by board side. They have no A-number assigned here. Their normalization uses an external rational series. Please see each result's source notes before reuse.

For cross-checks only, the placement audit also uses [A287227](https://oeis.org/A287227), [A348130](https://oeis.org/A348130), [A178721](https://oeis.org/A178721) and [A252593](https://oeis.org/A252593). Their inclusion does not claim an extension.

## Coverage levels and information

**29 December 2026.** The [new coverage table](results/bands/second_check.csv) contains all sets by score through deficit two in aggregate. For each queen count k and board side n the unrestricted maximum is also attained independently throughout the recorded range. For [A374935](https://oeis.org/A374935) and [A374936](https://oeis.org/A374936) use the maximum column and the independent formulas above. For [A376732](https://oeis.org/A376732) cross-check the triangle offset first. In particular 20 at (5,17) counts optimizers, while 233 is the maximum. Similarly 16 at (6,21) counts optimizers and 347 is the maximum.

Independent frequencies at deficit j are countj minus attacksj. Each such placement allows n squared minus maximum plus j insertions. The [data dictionary](results/bands/check-note.md), [least cutoffs](results/bands/verify.py) and [two-search comparison](results/bands/compare_checks.py) support these separate claims. The [information result](results/signals/README.md) describes an asymptotic rate. It contributes no exact terms to A348129 or A000170. No sequences were submitted in this round.

## Representation width

The [width distributions](results/width/check_width.txt) refine the count of ordinary solutions [A000170](https://oeis.org/A000170) at orders 9 and 11. The sample space counts distinct symmetric images separately even when minimizing over orientations. The [limit law](results/width/width.pdf) concerns a statistic of these solutions. No new terms of the count are claimed.
