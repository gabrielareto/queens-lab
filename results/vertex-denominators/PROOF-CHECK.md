# Proof record · 1 January 2027

## Target and evidence

The target in Question.lean was fixed before writing the extension. SHA-256 `54039ee9a0a1f4bda7fce63c1336fd4a6f923bb7e946de52118211d2773f0b81`. An AI reviewer received only this specification and the expression ∀ q ≥ 9, FirstQuestion q. Its reading was checked against a separate AI reviewer’s reconstruction from Parker and CHZ. Both found that it requires uniqueness in the real ambient space and a positive **least** denominator, with attacks allowed. The second reviewer also checked the compiled theorem statements, the directions of the induction and the lcm implication. This is separate from checking the proof terms.

| Source claim | Formal evidence | Meaning and limit |
|---|---|---|
| CHZ IV §2, Parker §2 | VertexQuestion.Vertex | Both closed bounds and all four types of incidence are present. All eight groups of active equations constrain the same real comparison point. Uniqueness is equivalent to an independent subsystem by elementary linear algebra. |
| CHZ IV Lemma 2.1 | Clears, Realized, Corner.normalize | Integer numerators are existentially quantified for each coordinate of the same configuration. Every smaller positive multiplier is excluded. No prior rationality assumption. |
| Parker §3, Tables 2 and 3 | seed9, seed10, seed11, firstA, directStart, firstB | The nine- and eleven-queen lifts use Parker’s proofs directly. The ten-queen shortcut has its own elimination. The span in the short direction can be less than the side of Parker’s square. |
| Parker §6, Question 2 | answer, familyA, familyB, direct, tenPercent, bound, stronger | Unconditional existence at each integer size and the resulting inequalities for any upper bound. Maximality, the rate of growth of the maximum and a uniform upper estimate are outside these claims. |
| CHZ IV Conjecture 6.5 | missing, at12 through at31 for the seven specified sizes, sevenSizes | A forbidden prime power belongs to a realized denominator at each size. No period assertion and no assumption about realizing intermediate integers. |

The geometric rank argument and the equivalence of singleton intersection with a choice of 2q independent rows are ordinary mathematical arguments. Lean proves uniqueness directly. The maximum exists because there are only finitely many active systems and corners occur. By definition it bounds every witness. The same reasoning applies to common multiples. The statements `bound`, `stronger` and `sevenSizes` formalize the corresponding implications for arbitrary bounds and common multiples.

## Executed checks

- The two upstream files from [commit 908bbcfe](https://github.com/Mind37/queens-vertex-denominators/tree/908bbcfe158210450c9df74a4e85bd8ad8b0e47b/lean) were compiled unchanged with Lean 4.33.1 on Linux and Parker’s pinned Mathlib. For the bundled build the sole change to each upstream source is replacing the umbrella import with five specific imports. [Byte comparison](logs/sources.txt) can be reproduced without a network connection.
- [Clean compilation and fresh replay](logs/lean.txt) cover Question through Verification. The `leanchecker --fresh` command replays Verification including imported constants with the Lean kernel. The later [consequence and control module](logs/consequences.txt) was compiled and replayed over its imports. A separate [clean build](logs/rebuild.txt) with Lake environment setup compiled all twelve files together. Its initial source-kind warning reflects the local installation of the pinned Mathlib source in place of a Git checkout. The distributed lakefile names the same commit, and the fresh online dependency download route was not tested.
- All inspected theorems use only propext, Classical.choice and Quot.sound. Verification checks actual dependency on Queens9.unique and Queens11.unique in the proof terms. No signed external attestation, different kernel or human mathematical review is asserted.
- [Independent exact arithmetic](logs/exact.txt) reconstructs the systems in Python 3.12.16 using the standard library. The 24 checks in A, 22 in B and 23 in C are finite tests. The proof for unbounded q is the induction.

## Negative controls

1. Replacing the first new height 61 by 60 in A drops the attack and full ranks to 16 and 19 for ten queens. The point fails the vertex test.
2. Doubling A at size 10 gives a span of 112 and the same least denominator of 56. This tests that span alone is insufficient without primitiveness.
3. At the all-zero corner with nine labels, 35 clears the coordinates and exceeds 34. One already clears them. The theorem multipleTrap checks that removing leastness would admit this false witness.
4. The number 56 exceeds 55 but divides lcm(1,…,55). A large witness by itself does not decide the lcm question.
5. The source check also rejects a one-byte modification of each restored file.
