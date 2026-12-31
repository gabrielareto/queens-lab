# Optimal and near-optimal covers by five and six queens

[Hexagon 2612.11675v1](https://hexagonmath.org/2612.11675v1) · [PDF](bands.pdf) · [TeX](bands.tex) · [Source ZIP](queen-covers-hexagon.zip) · [Version record](../../docs/papers.md)

All placements on distinct cells compete. A square counts if occupied or attacked. Distinct images under board symmetries count separately. The three levels consist of placements scoring exactly the maximum, one less and two less.

* [Small witness checks](check_dilates.py) explain the ten extra ties for five queens at side 17 and a six-queen cover of 347 squares at side 21. A witness alone supplies a lower bound.
* [Search proof and data dictionary](check-note.md) · [Complete table](second_check.csv) · [Two searches and set comparison](compare_checks.py) · [Cutoff tests](verify.py).
* [Lean proof](../../lean/SixBands.lean) transfers ten finite hypotheses to all larger sides from 48. [Scope and reproduction](../../lean/pair-review.md). The hypotheses include the auxiliary independent bounds for two through four queens from the [coverage checks](../coverage/README.md). Their verification is external to Lean.
* [Earlier six-queen checks](../six-queens/README.md) and [vacancy counts](../vacancies/README.md) give overlapping data. The same six-queen witness appeared in the [earlier threshold paper](https://hexagonmath.org/2612.08609v1). The new comparison includes attacking placements at all three levels and a common treatment of the two queen counts.

From the root run `python3 -B tools/check.py --full` with Python 3.10+ and C++17. For only the unrestricted audit use `python3 -B results/bands/verify.py --full`. The two programs agree on the complete families. They share the subadditivity bound for unions and AI provenance. The search is finite and combinatorial, with no assertion of scalability for growing queen counts. The paper explains how the proof replaces every search beyond side 49.

Gabriel Arellano directed the project and proposed the frame and free-cell approach. ChatGPT generated the search programs, arguments, formalization and tests. No independent human review or claim of priority is implied.
