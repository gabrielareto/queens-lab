# Sequence index

Snapshot checked on 26 December 2026. A file named like a b-file here is a local candidate with two integer columns. An A-number identifies an existing OEIS entry. Inclusion here says nothing about acceptance of an update.

| OEIS | Quantity | Evidence in this repository | Data |
|---|---|---|---|
| [A348129](https://oeis.org/A348129) | $T(n,k)=Q(k,n)$, flattened at $n(n+1)/2+k$ | [Audit](results/placements/README.md) of 70 entries beyond index 65. The contiguous candidate stops at 77. | [0–77](results/placements/b348129.txt) · [checks on 66–135](results/placements/extension.csv) |
| [A374934](https://oeis.org/A374934) | $M_4(n)$ | [Proof](results/coverage/README.md), formula from 11 | [4–100](results/coverage/b374934.txt) |
| [A374935](https://oeis.org/A374935) | $M_5(n)$ | [Proof](results/coverage/README.md), formula from 13 | [5–100](results/coverage/b374935.txt) |
| [A374936](https://oeis.org/A374936) | $M_6(n)$ | [Proof and exception](results/six-queens/README.md), formula from 22 | [6–100](results/six-queens/b374936.txt) |
| [A376732](https://oeis.org/A376732) | Joint table of maximum coverage | [Existing b-file](https://oeis.org/A376732/b376732.txt) includes the three columns through 22. In particular index 216 already gives 347. | Compare the columns above. |
| [A000170](https://oeis.org/A000170) | $Q(n,n)$ | [Terminal insertion identity](results/vacancies/README.md) and [diagonal checks](results/placements/README.md) | No extension claimed. |

The individual coverage entries consulted ended at 18. Against the **joint** table, the additional range here begins at 23. The formulas also give every later side. The three columns share a common argument.

## Related results with different indexing

The [four thresholds](results/thresholds/README.md) are functions of the **number of queens**. The [small table](results/thresholds/thresholds.csv) has one row per queen count. The [board records](results/thresholds/boards.csv) allow attacks, whereas the three OEIS columns above require independence. In particular A374934 concerns the optimal score. The coincidence of its linear formula's starting side with the persistence threshold 11 requires separate proofs. Neither table is presented as an OEIS extension here.

[First three vacancy frequencies for six queens](results/vacancies/frequencies.csv) are indexed by board side. They have no A-number assigned here. Their normalization uses an external rational series. Please see each result's source notes before reuse.

For cross-checks only, the placement audit also uses [A287227](https://oeis.org/A287227), [A348130](https://oeis.org/A348130), [A178721](https://oeis.org/A178721) and [A252593](https://oeis.org/A252593). Their inclusion does not claim an extension.
