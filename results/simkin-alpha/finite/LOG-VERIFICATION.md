# Two checked logarithmic means on the finite board

**Result for the saved profile.** Let $N=2^{1024}$. The theorem [log_tests](LogDone.lean) checks both orientations of each of the 64 axial and 128 diagonal polynomials. The theorem [log_means](LogMeans.lean) bounds the two corresponding rational grid means. Neither theorem has a numerical hypothesis. The profile, nodes, local entries and digit target are unchanged.

Write $L_a$ for the mean of [logSeries](LogSeries.lean) on the axial factor, on $N$ midpoints. Write $L_h$ for the mean of that series **minus the diagonal factor** over $2N-1$ sum diagonals, with a final zero and denominator $2N$. Write $a_q$ for the mean of entries in block $q$ of [pieces.txt](pieces.txt) after division by $10^{144}$. The two formal inequalities are

$$|L_a-a_{\rm la}|\le 2\cdot10^{-135},\qquad |L_h-a_{\rm lh}|\le 2\cdot10^{-135}.$$

Let $R$ be the true mean row residual of the finite trial and $B_q$ its rational objective. By the [fold identity](PriceFold.lean), $B_q=5-R-2/N+2L_a+4L_h$. Thus [value_plus_row](LogMeans.lean) proves

$$\left| B_q+R-\left(5-2/N+2a_{\rm la}+4a_{\rm lh}\right)\right|\le12\cdot10^{-135}.$$

This last bound isolates the contribution of the logarithms. A bound for the objective by itself still needs a bound on $R$.

## How the kernel checks a polynomial

On a piece write $P=p/2^{320}$ for the positive factor and $G=g/2^{528}$ for a polynomial approximation to its logarithm. Put $C=G-dP$, with $d=0$ on an axial piece and $d=1$ on a diagonal piece. The generator proposes integer coefficients of $C$, a derivative residual, a binary shift and the original or reflected coefficients. The local proof checks the following facts.

1. [Reflection](ReflectCert.lean) identifies the factor with the actual polynomial or its reflection. The constant term and absolute coefficient sum bound $1/6\le P\le6$ on $[0,1]$.
2. [Anchor](Anchor.lean) reduces $P(0)$ by a power of two to $[2/3,4/3]$. A 320-term fixed-point log expansion bounds the error after integer divisions. This gives $|\log P(0)-G(0)|\le10^{-143}$. The generator uses a different expansion to propose the starting coefficient. The board's own rational log series has 288 terms.
3. [Packing](Packing.lean) proves the polynomial identity for $r=p g'-2^{528}p'$ by evaluating both sides at $b=2^{1024}$. A bound on the sum of absolute coefficients of the difference, strictly below $b$, makes this deterministic. Its constant coefficient is divisible by $b$ and must vanish. Divide by the indeterminate and repeat. The same argument checks reflection using the weighted mass of the original polynomial. No probabilistic equality test is involved.
4. The mass of $r$ gives $|PG'-P'|\le10^{-144}$. [LogContact](LogContact.lean) bounds the deviation of $G$ from $\log P$ by $10^{-142}$ via the mean value theorem. [IntegralCert](IntegralCert.lean) accounts for rounding each signed integer division in the coefficient sum. For $C=\sum c_j x^j$ it bounds $|\sum c_j/(j+1)-\mathrm{record}|\le10^{-137}$.
5. [LogSound](LogSound.lean) proves the exact implication to [LogModel](LogModel.lean). The generated tables are type-checked against the saved profile and target lists. [LogMeans](LogMeans.lean) applies the grid estimates allowing a possible exception for the terminal sample of a piece. This includes the padded endpoint.

The integers and the order of the pieces are checked by Lean. The Python scripts generate candidates, so their correctness is not a premise of the theorems. The data are fixed by the Lean definitions. Equality to external files and faithful interpretation of the ordinary counting problem require separate inspection.

## Remaining proof and cost

The final declaration in [LogDone](LogDone.lean) has type

~~~lean
AlphaBoard.Pieces.remaining :
  AlphaBoard.Pieces.CellTests AlphaBoard.Pieces.saved → Rate129.Goal
~~~

[CellTests](Handoff129.lean) contains three tests for the first row moment, second row moment and second sum-diagonal moment. They concern 128, 128 and 256 saved entries respectively, each used in two orientations. See [the required local identities](Compression.lean) and [the numerical argument](TRANSFER.md#4-evidence-for-the-local-hypotheses). The hypotheses require uniform identities for segments and validated error bounds for the moments. Checking stored numbers alone cannot supply them. The 129 significant digits remain a computer-assisted result. The separate [general algorithm](Audit.lean) is unconditional and exhaustive.

[Counting the loops](cell_cost.py) for the full-degree calculation in [verify.hpp](../src/verify.hpp) gives 420,741,120 row terms and 841,482,240 diagonal terms. There are 214 outer nodes, two halves, three bands and 80 inner nodes. The count concerns one direct numerical method. The proof obligation has no known cost lower bound of this size.

The optional probe checks eight small vectors with precomputed integer factors, using the first eight outer nodes and first inner node in the first band. Its 32,768 terms cover one row summation pattern. Loading the inputs is included in the elapsed time. It checks neither the factor evaluations nor any of the three hypotheses. [Timings and checks](log-checks.txt) are local observations. Further proof work would benefit from compressing a complete moment calculation, including its error estimate, before considering a larger replay.

## Reproduction

Use the [pinned Lean toolchain](lean-toolchain) and Mathlib dependency. From this directory with dependencies prepared and Python 3.10 or later, run

~~~sh
lake env bash replay.sh
JOBS=2 lake env bash replay_logs.sh
python3 -B cell_cost.py
# Optional timing probe
lake env python3 -B cell_cost.py --probe
~~~

The second command regenerates 96 batches in a temporary directory, builds them and combines them with the previous modules. It retains the compiled dependencies for downstream imports. Set JOBS to 1 for lower parallelism. The [negative checks](negative_log.py) change two means by opposite amounts of $10^{-130}$, preserving their sum. Additional tests use the wrong orientation, add a unit to a residual coefficient or omit the diagonal correction. They prove rejection of those particular witness checks. The final declaration also tests that omitting the premise does not produce the target by direct application.

Both local builds used Lean 4.37.1 and a shared Mathlib cache. The first run initially failed to locate the generated imports. Adding the batch directory to the search path fixed that packaging error. The second used fresh copies of the sources and regenerated the batches. The two generated table theorems report no axioms. The resulting bounds and conditional theorem use only propositional extensionality, classical choice and quotient soundness. A separate AI reading of the statements checked the fields, orientations and remaining assumptions. It did not independently verify the proofs. No third-party or human certification is claimed.
