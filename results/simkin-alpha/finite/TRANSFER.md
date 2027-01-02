# From local calculations to the ordinary counting rate

The [earlier reduction](NUMERICAL.md) gave five rational tests on a board of side $N=2^{1024}$. This revision uses the **same 129-digit target, witness and solver**. It proves that the two maximum tests follow from the corresponding mean-square bounds for this particular table. It also formalizes a way of obtaining the remaining three tests from local calculations.

**Status of the result.** The 129 significant digits remain a computer-assisted result. The Lean proof of the rate is unconditional. The Lean proof of its specific digits is conditional. [Handoff129](Handoff129.lean) ends at the following type.

~~~lean
AlphaBoard.Pieces.conditional_129 :
  AlphaBoard.Pieces.CellTests AlphaBoard.Pieces.saved →
  AlphaBoard.Pieces.LogTests AlphaBoard.Pieces.saved →
  Rate129.Goal
~~~

The [subsequent logarithm proof](LOG-VERIFICATION.md) discharges LogTests and bounds both grid means unconditionally. Only CellTests remains in the [updated implication](LogDone.lean). In particular, proving the recorded values pass a numerical threshold is different from proving that those values enclose the required quantities. The first is a kernel computation in [Pieces129](Pieces129.lean). The moment estimates still use the local arguments below and executable arithmetic outside Lean.

## 1. Removing two tests

[Three](Three.lean) establishes the equivalence of the old condition with just the two squared-error tests and the rational price band.

* [Continuity](Continuity.lean) checks every polynomial's length and coefficient mass and all 190 **interior** seams, including a jump allowance of $10^{-40}$. A label displacement at most $N/10^{24}$ changes the corresponding factor by at most $10^{-18}$. The proof uses Horner differences and, if necessary, both traces at the intervening seam.
* [Fiber](Fiber.lean) propagates this estimate through the four factors and the line averages. On a sum diagonal, common rows have changed column and difference indices. Each of the two unmatched ends contains at most as many terms as the displacement. There is no wraparound. Residual changes are bounded by $10^{-8}$.
* [Window](Window.lean) takes an interval of $\lfloor N/10^{24}\rfloor+1$ indices containing a putative violation. The interval can abut either endpoint. A residual above $10^{-5}$ in magnitude forces the magnitude on the entire interval to exceed $10^{-6}$. The sum of squares would exceed $N/10^{36}$. Both required energy bounds are stronger than this.

This argument avoids a Legendre sup estimate and does not infer a uniform bound from a mean-square bound alone. The ability to control jumps is essential.

## 2. What the local records contain

[The collector](collect_pieces.py) inserts accumulators in a temporary copy of the full-degree checker. The main executable and the archived inputs are unchanged. The run took 219.677 seconds wall time on four threads here. The accumulated first and second numerators must agree exactly with their original sums. The four global outputs must also reproduce [full.txt](full.txt) byte for byte. This is a consistency check on shared C++ code. [The independent fractional audit](audit_pieces.py) and the Lean arithmetic guards have separate implementations.

[pieces.txt](pieces.txt) records signed integers divided by $10^{144}$, rounded toward minus infinity. The squares are stored **before** the earlier inflation $E=2^{70}/2^{528}$. The new proof uses its own explicit margin. Local means use the normalized coordinate on each listed piece.

| Key | Entries | Quantity | Physical grid |
|---|---:|---|---|
| r | 128 | Row residual | 256 half-panels, midpoints |
| r2 | 128 | Row residual squared | 256 half-panels, midpoints |
| p2 | 256 | Sum-diagonal residual squared | 512 half-panels, right endpoints |
| la | 64 | Log of the axial factor | 128 panels, midpoints |
| lh | 128 | Log of the diagonal factor minus that factor | 256 panels, right endpoints |

Each folded entry appears twice, once in each orientation. [Paired](Paired.lean) proves the average identity. [PriceFold](PriceFold.lean) adds one **zero** at the missing end of the diagonal grid, preserving its sum. Write $a_q$ for the mean of the stored entries with key $q$. The resulting rational center is

$$B_* = 5-a_r-2/N+2 a_{\rm la}+4 a_{\rm lh}.$$

[Panel](Panel.lean) gives each mean an allowance $\tau=2\cdot10^{-135}$. The diagonal square sum is divided by $N$ in the target but has $2N$ terms after padding, hence its factor two. The price uses an allowance $(1+2+4)\tau$.

| Comparison after including allowances | Remaining margin, approximate |
|---|---:|
| $10^{-130}-(a_{\rm r2}+\tau)$ | $1.58696\cdot10^{-132}$ |
| $1/(2\cdot10^{134})-2(a_{\rm p2}+\tau)$ | $9.93527\cdot10^{-136}$ |
| $B_*-7\tau-(D+0.641)/10^{128}$ | $8.12117\cdot10^{-132}$ |
| $(D+0.643)/10^{128}-(B_*+7\tau)$ | $1.18508\cdot10^{-131}$ |

The kernel checks exact rational inequalities, including the $2/N$ term. [Guards129](Guards129.lean) rejects doubling the recorded row squares and shifting each axial log by $10^{-128}$ even though both changes preserve the lengths. It also checks the weighted coefficient bounds on the input table.

## 3. Formal grid estimates

For a polynomial $p(x)=\sum_{j=0}^d c_j x^j$ use $I(p)=\sum_j c_j/(j+1)$. [SumPower](SumPower.lean) proves directly, without invoking an integration library, that

$$
\left|\frac{1}{m}\sum_{i=0}^{m-1}p((i+t)/m)-I(p)\right|
 \le \frac{\sum_j |c_j|}{m},\qquad 0\le t\le1,\quad m>0.
$$

For a monomial the difference of the endpoint powers of order $j+1$, divided by $j+1$, lies between the left and right rectangle values of order $j$. Their total difference telescopes. The [checked rules](Quadrature.lean) have an error at most $258\,\sum_j|c_j|/2^{528}$ against the same functional.

**Outer step.** Each polynomial through degree 426 may have coefficient mass up to $10^{12}$. Each true sample may differ by $11\cdot10^{-136}$, with one additional allowance of $10^{12}$ at a single index per piece. This handles either seam value and the padded diagonal. The recorded number must be within $10^{-136}$ of the outer rule. For $m\ge2^{1016}$, [local_transfer](Panel.lean) proves the resulting mean error is at most $\tau$. The proof includes the cost of the exception, the grid error and the quadrature error. [LocalTransfer](LocalTransfer.lean) then reindexes the actual grid and proves all three global comparisons.

**Inner step.** [Lines](Lines.lean) expresses each line as a function of one index. Outside a sum diagonal the function vanishes. [InnerSum](InnerSum.lean) accepts a partition with disjoint coverage, including zero-length pieces. [Compression](Compression.lean) uses 2048 slots, degree at most 159 and coefficient mass at most 625. For an exact polynomial on each slot it gives an error at most

$$
625\left(\frac{2048}{N}+\frac{258}{2^{528}}\right)\le10^{-150}
$$

on the line mean. It also proves the transfer through a first or second power. The test in [Compact129](Compact129.lean) has no sum over all cells of a line. It still quantifies over sample locations. A proof uniform in those locations is required.

## 4. Evidence for the local hypotheses

The first argument identifies the remaining proof obligations. The second describes the original Python audit. The [kernel proof for the logarithms](LOG-VERIFICATION.md) uses a separate integer check.

### CellTests

For each fixed row, cut the physical unit interval at the knots of the other axis and of the two slant factors. For each fixed sum diagonal, cut at the two support ends, the knots of the two axes and the knots of the other slant. Each axis has at most 127 interior cuts after reflection and each slant at most 255. Three varying factors and two support ends give fewer than 800 cuts. Make any sampled seam a singleton. The open runs and the singleton slots together number at most 1601. Fill unused slots with empty runs. Reading them in order gives the equivalence of index sets in LineRule.

Every breakpoint in a line is an integer or half-integer grid step, since the mesh divides $N$ and the slant on a fixed diagonal has slope two. For a nonempty open run its midpoints have at least half a step of clearance from each cut, so its affine parametrization on the closed unit interval stays in the closure of the relevant pieces. On a singleton take the constant polynomial giving its actual value. Use the zero polynomial outside support, also on the extra padded line.

At fixed outer position only three factors vary, giving degree at most $3\cdot53=159$. Any affine map of the unit interval into itself has coefficient mass at most two. The kernel test $\sum |c_j|2^j<5$ after division by the file scale gives a bound of $5^4=625$ on the four-factor product. The line average therefore meets the hypotheses of the inner estimate. The residual after adding the vacancy when required and subtracting one is below 10000 in absolute value, including the inner-rule error.

For the outer witness choose the continuous folded residual itself or its square in physical panel coordinates. The [three-band calculation](NUMERICAL.md#2-numerical-inputs-and-quadrature) gives degree at most 213 or 426 and coefficient mass at most $2^{24}$. This also works for the reversed orientation since the affine arguments still map the unit interval into itself. The [inner midpoint comparison](NUMERICAL.md#3-transfer-to-the-fixed-grid) costs at most $10^{12}/N$. Including the line-rule error costs less than $10^{-136}$ even after multiplication by 20001 for the square. A right endpoint at a seam, including the padding index, can use the single-exception allowance.

For a stored mean, the C++ numerator per piece differs from the original-orientation outer-rule value by at most $2^{65}/2^{528}$ from Horner rounding and the inner rule, as in [the error calculation](NUMERICAL.md#2-numerical-inputs-and-quadrature). Reflection preserves $I(p)$ by a change of variable. Comparing either orientation to it costs at most $2^{24}\cdot258/2^{528}$ apiece. Adding both errors and $10^{-144}$ for storage is below $10^{-136}$. The C++ replay checks exact agreement of the aggregates with the parent run. These estimates explain why the local tests can succeed. Their proof for the actual segments and the evaluation of their polynomial sums are still required in Lean.

### LogTests

[LogIndex](LogIndex.lean) checks the indexing at axial midpoints and at diagonal samples strictly inside a physical piece. The right edge is dealt with by the exceptional allowance. The [independent audit](audit_pieces.py) works directly with each of the 192 input polynomials $P$ and also with its exact transform $P(1-x)$, making 384 checks. It builds a polynomial $G$ of degree at most 426 for $\log P$ using the coefficient recurrence from $PG'=P'$. The checks use integers, including for the high-degree tail of the product.

1. Bound $P$ between $1/6$ and 6 on the entire piece using its constant coefficient and the sum of absolute nonconstant coefficients.
2. Enclose $\log P(0)$ by scaling to $[1,2]$ and using 182 terms of $2\operatorname{atanh}((x-1)/(x+1))$. At scale $2^{528}$ all powers are rounded down. The multiplier is at most $1/9$, so the error in the state is at most $9/8$ units. Each series term costs at most four units including the division. The tail is below one unit since $3^{365}>3\cdot2^{528}$. The audit also bounds $\log 2$ and reverses the endpoints for a negative exponent.
3. Check $|\log P(0)-G(0)|\le10^{-143}$ and the coefficient mass of $PG'-P'$ at most $10^{-144}$. [LogContact](LogContact.lean) proves $|\log P-G|\le10^{-142}$ on all of $[0,1]$ under these conditions.
4. For $c=G$ on an axial panel and $c=G-P$ on a diagonal panel, check coefficient mass at most $10^{10}$ and $|I(c)-\mathrm{record}|\le10^{-137}$ by common denominators. [LogModel](LogModel.lean) combines this with the grid and log-series bounds. Python proposes coefficients. The later Lean proof checks the polynomial identities, estimates and matching to the saved entries in the kernel.

The audit checks four deliberately invalid global inputs as well. Swapping the units convention or changing the last truncated digit cannot be justified by this argument. The digit target remains the [original one](Target.lean).

## 5. Reproduction

From the finite directory, with Python 3.10 or later, the first two commands use only the standard library. The collector requires g++, OpenMP and GMP as in the [main instructions](../README.md).

~~~sh
set -eu
python3 -B audit_grid.py
python3 -B audit_pieces.py
python3 -B collect_pieces.py > local-pieces.txt
cmp local-pieces.txt pieces.txt
python3 -B make_pieces.py
git diff --exit-code -- Pieces129.lean
lake env bash replay.sh
JOBS=2 lake env bash replay_logs.sh
~~~

[The replay log](transfer-checks.txt) covers the 20 modules of the local transfer. The [logarithm replay](log-checks.txt) is separate. They were rebuilt in two clean directories against two copies of the previous project modules, with a shared Lean toolchain and Mathlib cache. The logs agreed byte for byte. An independent AI reading checked the indexing, normalization and margins of the first local reduction. It did not supply proofs of the remaining hypotheses. No independent external certification or human mathematical verification is claimed.
