# Two finite Lean checks

Use Lean 4.37.1 as pinned here. These are separate targets from the existing linear-threshold formalization. The new files sit beside Targets.lean. They do not change its dependencies or default Lake targets.

## Five and six queens

[SixBands.lean](SixBands.lean) imports the original geometry from [Score](Queens/Score.lean), [Cross](Queens/Cross.lean) and [Shadow](Queens/Shadow.lean). Coordinates remain fixed. Scores are lengths of duplicate-free lists of lattice cells covered by a queen, including occupied cells. The theorem [sharp_tail](SixBands.lean) uses two finite hypotheses.

* `Bases` asks for the six upper bounds B from the paper for independent placements of 2, 3 and 4 queens on sides 15 and 16.
* `Anchors` asks, for each of 5 and 6 queens on sides 48 and 49, that the maximum over **all** placements of distinct cells is B and that every placement within two of B is independent with all coordinates in the interval from −5 to 5.

Given these ten cases, the proof derives the stated unrestricted maxima, independence and centrality through deficit two, and pointwise equality within each exact deficit 0, 1 and 2 between sides n and n+2 for every n ≥ 48. Deleting an attacker, excluding the edge, transferring both ways and inducting over both parities are part of the proof. Tuples include all labellings. Pointwise equality implies equality of the underlying families. The ten numerical inputs, all other finite computations, symmetry reconstruction, smaller cutoffs, and counts of unlabelled sets remain outside Lean.

## Reports at known occupied axes

[MaskLists.lean](MaskLists.lean) checks only the finite probability inequalities behind the list-size corollary. Take the entries of each list once, with a distribution w on observed axes A and conditional probabilities p on reports Z. The accepted reports may depend on the observed axes.

* `list_bound` proves that success is at most the probability of an arbitrary exceptional event plus m times u, if each list has at most m reports and every atom outside that event has conditional probability at most u.
* `short_list` constructs a list whose size times u is at most one for every axis pair. Its failure probability is exactly the probability of conditional mass strictly below u.

The probabilities and thresholds in these proofs are rational. The uniform finite placement law gives rational probabilities on its support. In the first bound a real cutoff can be replaced by the largest conditional mass off the exceptional event (zero if there is none). In the second, round the real cutoff upward to the smallest mass meeting it, or use a larger rational if none qualifies. These translations are mathematical observations outside Lean. Concentration, the entropy argument, asymptotics and the applications are not formalized.

## Reproduction

Run in this directory.

```sh
lake build Queens
lake env lean SixBands.lean
lake env lean MaskLists.lean
sh replay_pair.sh
```

The last command needs the Lean and Lake tools on the path and Linux support for Lake's additional sandbox. It works in a fresh temporary directory. The script builds the four imported geometry files, the two proof modules and two separate export modules, prints the axioms, replays both proof modules against their imports, then generates and compares the exports for exactly these three theorems. As with other builds, review source before running. [BandsListChallenge.lean](BandsListChallenge.lean) recites the selected statements and definitions separately, with three deliberate placeholders. [BandsListSolution.lean](BandsListSolution.lean) imports the proof files only. No placeholder enters the solution. The questions were extracted from the proof files and provide a comparison of the recorded interfaces. This procedure cannot establish that the Lean claims faithfully express the mathematical intention.

ChatGPT produced the formalizations and tests. The three axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. Both Lean module replays succeeded. See [check.log](check.log) for the version, Git blob IDs in file order and kernel output.

[The recorded comparison](pair-report.json) accepted the three statements, axiom checks and all six kernel checks (Lean default, Lean paranoid, Lean4Lean, nanoda, con-leche and con-ron). The first export trial lacked required kernel primitives. The final script lists those primitives. The extra Lake sandbox could not open a loopback socket on this host. The successful local run therefore used the same locally generated exports with Lake’s extra sandbox off. Build and export steps are marked skipped because the command consumed explicit exports. Treat this as a check of the selected exports. It provides no independent human review or assurance about untrusted code.
