# Row and column information in random queen placements

[Hexagon 2612.11677v1](https://hexagonmath.org/2612.11677v1) · [Published PDF](https://hexagonmath.org/pdf/2612.11677v1) · [TeX](signals.tex) · [Source archive](https://hexagonmath.org/src/2612.11677v1/files) · [Version record](../../docs/papers.md)

**Version 1** uses the revised proof of Lemma 2 on page 3. The permutation matrix has weight $1/n^2$ so that every shorter diagonal stays strictly below capacity. The [earlier draft](archive/2026-12-29/README.md) is retained for comparison.

What is lost by keeping just a list of the most frequent colour patterns? The occupied rows and columns are supplied for free. Each row and each column reports one symbol from the cell it contains. The two symbol rules can be different. The proposed theorem gives the exponential rate of the shortest lists retaining a fixed positive fraction below one of uniform legal placements, even for biased labels and a changing density. On an ordinary board with checkerboard colours this rate is log 4 per queen. Whole lists can still be aggregated by other algorithms. No general complexity lower bound follows.

## Proof map and checks

* Section 2 defines the single-cell prediction from an entropy maximizer. The rate is a sum of two conditional entropies for that auxiliary law. True conditional probabilities are measured under a uniform placement.
* Sections 3–5 compare a weighted exposure bound with an exponential-scale lower count. The endpoint uses Simkin’s count. Section 6 transfers a row concentration estimate using a separate smoothing scale and controls the joint event. Section 7 compares sparse draws with nonattacking rooks. The conclusion averages over the actual axes. Exceptional axis sets are allowed.
* Sections 8–9 explain the role of balance **under the weights**. The second application assumes an appropriate perfect matching count in a regular system with at most one label in common between distinct cells. Examples include permutations, some Latin squares and the admissible toroidal boards. A transversal-free square has no such probability law.
* [Lean proofs](../../lean/MaskLists.lean) check the two finite rational list inequalities. See [review and limitations](../../lean/pair-review.md). The entropy estimates, concentration arguments, uniformity in k and matching applications still depend on the written proof.
* Run `python3 results/signals/verify.py` from the root. The [small exact checks](verify.py) use rational arithmetic for 384 list tests and 288 comparisons of the two-report weights. These are unit tests, with no numerical extrapolation or enumeration for large boards.

## Provenance

Gabriel Arellano asked whether the colour split in [Peter Allen Webb’s computation](https://github.com/peterallenwebb/pnqueens) extends to other information. An AI-generated project note dated 26 December 2026 studied periodic Latin colours. The present argument treats arbitrary pairs of fixed finite alphabets and gives a two-sided statement with the occupied axes known. ChatGPT produced the proof, code and tests. The special examples rely on the counting results credited in the manuscript. No independent human verification or historical priority is asserted.
