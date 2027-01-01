# One corner is enough

Research note · 1 January 2027

For every q ≥ 9, the largest vertex denominator Δ_{q} exceeds F_{q}. In fact, for q ≥ 15 we obtain 10Δ_{q} > 11F_{q}. Here F₁ = F₂ = 1. Start at the occupied corner in Parker’s Table 3 [1].

Use the closed unit square and the four ordinary attack equations, given by equal values of x, y, x − y or x + y. A vertex is a point uniquely fixed by its active equations and board faces [2, §2]. Attacks are allowed. Its denominator is the least positive integer clearing every coordinate.

The diagram in the PDF shows the original box and two successive enlargements. Points in Table 3 order for the 10-queen start are (19, 0), (19, 26), (0, 29), (0, 19), (56, 37), (8, 29), (8, 37), (5, 26), (5, 24), (12, 19).

Figure 1. Use the original integer coordinates. The shading marks the original box. The panels use different scales. Each new point lies on a dashed diagonal and a solid line through an old queen.

Try it by hand. From P₄ take the diagonal x + y = 93 to the column x = 0 through P₂. From R take x − y = −93 to the row y = 0 through P₀. The next point is (56, −149).

## Why the step always works

Geometry. Use a rotation or reflection and a translation so the occupied corner is (0, 0) in a W × H box with W ≥ H > 0. Put a queen at (W, −W). It shares x = W with an old queen and x + y = 0 with the corner. A quarter turn and a translation, (x, y) → (y + W, W − x), send it to the origin in a tight (W + H) × W box. The next step is identical.

Rigidity. Parker’s 17 attack equations plus three fixations have a unique solution for q = 10 [1, Prop. 5]. Thus the attack equations have rank 17. In the new variables, the added equations have rows (1, 0) and (1, 1). Rank rises by two. It cannot exceed 2q − 3 at any size q, since two translations and a common scaling always survive and are independent.

Exact denominator. Translate both coordinate minima to 0 and scale the longer side to 1. All points are in the unit square. These three boundary fixations remove both translations and the scale, giving full rank 2q. The long span L clears every coordinate. Differences of 19 and 56 from the seed survive up to sign and axis. If d clears the coordinates, both 19d/L and 56d/L are integers, hence so is d/L. Indeed 3·19 − 56 = 1. Thus L is minimal.

## The bounds and their scope

First family. Take A₉ = 37 from Parker’s Table 2 and A₁₀ = 56 from Table 3. The corner step gives A₁₁ = 93 and then A_{q+2} = A_{q+1} + A_{q}. Since 37 > 34 and 56 > 55, induction gives Δ_{q} ≥ A_{q} > F_{q} for every q ≥ 9. These are witnesses. No claim of optimality is needed.

A second route to A. Add (0, 61) to Table 2 using the column of P₁ and the line x + y = 61 through P₂. This creates a 37 × 56 box with an occupied upper left corner. The next step is (−56, 5). Differences 24 and 37 are coprime. This gives the same spans as Figure 1 from q = 10, with different configurations.

Stronger family. For the eleven queens of Table 3, add (−82, 0) on the row of P₇ and the diagonal x − y = −82 of P₀. The 70 × 109 box becomes 152 × 109 with its lower left corner occupied. Differences 70 and 27 are coprime. In both starts the first extra queen is fixed by two independent equations, so the same proof applies [1, Props. 4–5].

| q | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Fibonacci | 34 | 55 | 89 | 144 | 233 | 377 | 610 | 987 | 1597 |
| A | 37 | 56 | 93 | 149 | 242 | 391 | 633 | 1024 | 1657 |
| B | — | — | 109 | 152 | 261 | 413 | 674 | 1087 | 1761 |

The same recurrence gives B_{q} > A_{q} from q = 11, by the comparisons at 11 and 12. At 15 and 16 we have 10·674 > 11·610 and 10·1087 > 11·987. Induction carries this margin forward. The exact growth of Δ_{q} remains open.

Relation to the spiral search. Parker’s search [1, §5] grew a restricted set of candidates from two queens. Here a configuration already beating Fibonacci supplies the starting box. The growth rule only has to preserve the advantage.

## A separate consequence for Conjecture 6.5

Let D_{q} be the least common multiple of all vertex denominators. Each d below divides D_{q}. Each is prime except 1024 = 2¹⁰. Since each prime power is greater than F_{q}, none divides lcm(1, …, F_{q}). This contradicts [2, Conj. 6.5] at all seven sizes.

Pairs (q, d) are (12, 149), (16, 1024), (17, 1657), (20, 7019), (24, 48109), (26, 133813), (31, 1484009).

A gives the first five and B the last two. Parker covered q = 9 and 11. The counting period divides D_{q}. Equality is a separate question, so Conjecture 6.4 remains open.

Checks and credit. Parker supplied the seeds and the original Lean proofs for 9 and 11. Gabriel Arellano directed the search and requested adversarial checks. ChatGPT and AI agents developed the extensions, proof, code and text. No independent human verification of the extension is claimed. The companion files include Lean proofs and exact Python tests through q = 32.

[1] Bill Parker (2026), Counterexamples to the Fibonacci conjecture for vertex denominators of nonattacking queens, Mind37, rev. 12 December, §§3, 5–6. https://doi.org/10.5281/zenodo.25109600

[2] S. Chaiken, C. R. H. Hanusa and T. Zaslavsky (2020), A q-Queens Problem IV. Attacking configurations and their denominators. Discrete Mathematics 343(2), 111649, §§2,6. https://doi.org/10.1016/j.disc.2019.111649
