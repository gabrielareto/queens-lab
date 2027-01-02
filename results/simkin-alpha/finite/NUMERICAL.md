# A finite certificate for the 129-digit prefix

**Follow-up.** [The local transfer](TRANSFER.md) eliminates both maximum tests, formalizes the remaining grid-averaging step and isolates the local polynomial obligations. The [logarithm proof](LOG-VERIFICATION.md) has since reduced the remaining assumptions to three local residual tests. This page records the original five-test reduction.

**Scope.** The [target](Target.lean) fixes the count by ordinary permutations, with integer diagonal exclusions, and defines the rate by the normalized root limit. Let $D$ be its 129-digit integer. The two claims are $\lfloor10^{128}\alpha\rfloor=D$ and $\lfloor10^{128}\alpha+1/2\rfloor=D+1$. The last four digits are 6094 and 6095 respectively.

[Check129](Check129.lean) proves **Check → Goal**. Its hypothesis is a concrete, decidable statement over rationals. [Totals129](Totals129.lean) checks the final numerical margins against [four exact rational inputs](full.txt) and proves **Transfer → Check**. The transfer from the actual board to those inputs is a computer-assisted argument below. **Lean has not checked Transfer or proved Goal unconditionally.** The route bypasses the identification of a continuous infimum with the limiting rate. It suffices for the two digit claims. The narrower [earlier interval](../evidence/128.bounds) uses a separate argument.

## 1. What the formal reduction proves

Use $N=2^{1024}$, solely as a mathematical device. Sample the [profile](../data/alpha129.txt) on the grid
$x_i=(i+1/2)/N-1/2,\ t_k=(k+1-N)/N$ for $0\le i<N,\ 0\le k<2N-1$. Use $A(2|x_i|)$ on both axes and $H(|t_k|)$ on both diagonal families. The cell value is $F(x_i,x_j)/N$, in the [notation of the continuous calculation](../METHOD.md#1-continuous-problem). A vacancy has value $H(|t_k|)$. Write $R_i$ for the excess row sum over one, $P_k$ for the excess of the plus-diagonal sum and its vacancy over one.

The kernel checks the 10,368 signed coefficients as a table of 64 axial and 128 diagonal polynomials, with the shape and the factor bounds in [Table129](Table129.lean) and [Profile129](Profile129.lean). Correspondence to the text file can be checked by regeneration. The five tests are

$$
\frac1N\sum_i R_i^2\le10^{-130},\qquad
\frac1N\sum_k P_k^2\le\tfrac12\,10^{-134},\qquad
\max_i |R_i|,\ \max_k|P_k|\le10^{-5},
$$

$$
D+0.641\le 10^{128}\,\mathrm{qvalue}\le D+0.643.
$$

Both sums use denominator $N$. The plus family covers an interval of length two. [Fold](Fold.lean) proves the symmetry reductions. [Value](Value.lean) and [LogSeries](LogSeries.lean) prove an absolute error of at most $6\cdot10^{-135}$ for the rational approximation of the logarithmic objective.

[MatrixFix](MatrixFix.lean) and [DiagFix](DiagFix.lean) repair a trial without assuming it is optimal. The axial correction is $u_{ij}=(-R_i-C_j+\bar R)/N$, with $C$ the column errors. Both diagonal corrections subtract the projected change and the old error. Both orientations count even when two fibers coincide as sets. The energy bounds give $2/(2\cdot0.077)+5/(2\cdot0.173)<28$. [Comparison](Comparison.lean) and [Reduction](Reduction.lean) bound the cost increment by $28\cdot10^{-130}$ and the other error by $K/N^2\le10^{-131}$. In particular the five tests imply

$$D+0.639\le10^{128}\alpha\le D+0.924.$$

This stays above the rounding threshold and below the next integer. The existence and uniqueness of the rate are unconditional in [Reduction](Reduction.lean).

## 2. Numerical inputs and quadrature

Use the folded residuals $r,p$ and scalar $B$ of [METHOD §1](../METHOD.md#1-continuous-problem). Here $U,V$ denote *upper bounds* on $\int_0^1 r^2$ and $\int_0^1 p^2$. The full-degree replay uses the same witness and C++ verifier as the reduced-degree run, with the optional degree reduction disabled. It uses 528 bits, 80 inner nodes and 214 outer nodes. On this machine the run took 262.131 seconds of wall time with four threads. This is a check of the degree reduction on this instance. The two runs share code and assumptions.

| Quantity | Full-degree result, abbreviated for display |
|---|---:|
| $U$ | $9.84110394181\cdot10^{-131}$ |
| $V$ | $4.57994244380\cdot10^{-138}$ |
| $10^{128}B_{\rm lo}-D$ | $0.641813517137$ |
| $10^{128}B_{\rm hi}-D$ | $0.641813517405$ |

All comparisons use the [full rationals](full.txt). The moment and log calculations are the ones in [METHOD §3](../METHOD.md#3-checking-a-dyadic-profile). The following additional power-basis check dispenses with the ellipse estimate and Chebyshev moment error for this replay.

Put $L=2^{528}$. The nodes and weights in [rule.txt](rule.txt) are integers $x,w$ scaled by $L$. For $j=0,\ldots,159$ on the inner rule and $j=0,\ldots,426$ on the outer rule, the integer test is

$$
\left|(j+1)\sum w\left\lfloor L(x/L)^j\right\rfloor -L^2\right|
\le 256L(j+1).
$$

The [31 batches](GridBatch) are combined in [Rules129](Rules129.lean). Lean checked all 587 inequalities with kernel reduction. The bound below compares the rule with the rational functional $\sum c_j/(j+1)$. The use of that functional for the actual panel integrals belongs to the argument outside Lean.

Since $\sum w<2L$, truncation costs at most $2/L$ on the normalized moment. For a polynomial with coefficient 1-norm $b$ the error is at most $258b/L$. See [the integer test](RuleData.lean), [the monomial estimate](MomentError.lean), [the polynomial estimate](Quadrature.lean) and [the separate Python replay](audit_rules.py).

The [coefficient audit](audit_grid.py) checks $\sum |c_j|2^j<5$ and $\sum j|c_j|<1$ on every piece. An affine map from $[0,1]$ into itself has coefficient 1-norm at most two. Thus each reparametrized factor has norm at most five. At fixed outer coordinate, the inner polynomial has degree at most $3\cdot53=159$ and norm at most $5^4=625$. Conversely, at fixed normalized position within a band, all four local arguments are affine in the outer half-panel coordinate. Indeed the two cuts are $x$ and $1-x$ in local coordinates. Their order is fixed on each half-panel, and interpolation between consecutive cuts is affine. Any partial diagonal at the boundary uses the same cuts. Each band length has norm at most two in panel units. There are at most three bands per inner panel, with panel width $1/M$ for $M$ inner panels. Integration of coefficients and the triangle inequality bound the norm of the residual by $3\cdot2\cdot625+5+1<4096$. Its degree is at most 213, and its square has degree at most 426 and norm at most $2^{24}$.

In units of $1/L$, inner Horner and integration errors are bounded by $8\cdot 9^3\cdot54+54+625\cdot258<2^{50}$. This uses total rule weight below two, the sum of physical band lengths at most one, the four-factor telescoping identity, and a separate term for the vacancy. True and computed residuals have magnitude below $2^{13}$. Propagating the square and then the outer rule gives $2^{65}+2^{24}\cdot258<2^{70}$, also sufficient for the mean. These are the inflations used in the code. The log integral enclosure still uses the separate directed series calculation of [logs.hpp](../src/logs.hpp).

## 3. Transfer to the fixed grid

We give details because a small integral residual alone need not control a sample on a specified grid. Define $\delta=10^{20}/N$.

**Elementary sum bound.** For interval length $\ell=1$ or $2$, tags in cells of length $1/N$, at most $b$ breakpoints including the endpoints, magnitude at most $M$ and derivative magnitude at most $d$ between breakpoints, the error is at most $(\ell d+4bM)/N$. On ordinary cells use the mean value theorem. At most two cells meet each breakpoint, and each costs at most $2M/N$. Dropping one endpoint tag costs at most another $M/N$. This accounts for the missing left endpoint in the diagonal grid. No continuity at knots is assumed.

**Inner sums.** For a row, use the midpoint sum in $y$ at fixed $x_i$. For a plus diagonal at $t_k$, integrate in $x$ with $y=t_k-x$, extending by zero outside the square. Then $t_k-x_i=x_{k-i}$ exactly whenever the index is in range. Thus each inner grid sum is the required midpoint sum. The integral errors before squaring are bounded by $10^{12}/N$ each. Indeed a varying factor traverses at most two monotone pieces of its argument with at most 128 panels each. Including support cuts, reflections and endpoints, 4096 breaks suffice. Each physical derivative is bounded by 256 from the coefficient test, so the product derivative is below $4\cdot6^3\cdot256<10^9$. The magnitude is below 8192. At an outer knot the fixed factor is evaluated on the prescribed side, and the remaining varying factors hit their own knots on a null set. The one-sided integral formula therefore agrees with the chosen trace by bounded convergence.

**Outer sums.** On each physical half-panel the residual has degree at most 213, and its square has degree at most 426 and norm below $2^{24}$. The change to a local half-panel coordinate costs at most a factor 256. The derivative of either polynomial function is below $256\cdot426\cdot2^{24}<10^{13}$. The same 4096-break bound suffices. Apply the elementary sum bound with $M=8192^2$. Replacing continuous samples by the inner sums costs at most an additional $4\cdot8192\cdot10^{12}/N$ for the square, using length at most two. The combined error for each mean or mean square is below $10^{18}/N$. In particular

$$
N^{-1}\sum R_i^2\le U+\delta,\qquad
N^{-1}\sum P_k^2\le 2V+\delta .
$$

For the uniform norms use the orthonormal shifted Legendre basis. On a unit panel the sum of squared basis values through degree 213 is at most $\sum_{j=0}^{213}(2j+1)=214^2$. Cauchy–Schwarz and rescaling a half-panel of length $1/128$ or $1/256$ give bounds $214\sqrt{128U}$ and $214\sqrt{256V}$ for both traces. Add $\delta$ for the inner grid errors. Squaring the positive excess over $\delta$ gives the two pointwise obligations of [Transfer](Totals129.lean).

**Price.** Expand the finite expression, with the log sum over all labels and the vacancy sum over both diagonal families,

$$
A_N=5-N^{-1}\sum_i R_i-2/N-N^{-1}\sum_l \mathrm{vac}_l
       +N^{-1}\sum_a\log q_a.
$$

The row term approximates $e$ as just proved. The two vacancy sums divided by $N$ approximate $4\int_0^1 H$. The two axes and both diagonal families in the logarithmic sums approximate $2\int_0^1\log A+4\int_0^1\log H$. Apply the same sum bound to each. In each term the factor is in $[1/6,6]$, its derivative is bounded by 256 and the log derivative by 1536. Thus each of the six remaining errors is smaller than $10^{12}/N$, even with a missing endpoint. Including $2/N$ gives $|A_N-B|\le\delta$. Add the formal rational log allowance $6\cdot 10^{-135}$ to obtain the price bounds in Transfer.

This argument uses continuous polynomials only to evaluate finite sums within stated margins. The remaining formal work is to check the panel identities, the enclosures and the grid comparisons against the actual data in a proof assistant. Evaluating all $N^2$ cells directly is not a practical way to discharge Check.

## 4. Replay and adverse controls

Run in this directory with the dependencies described in the [main instructions](../README.md). Temporary outputs are independent of the saved records.

~~~sh
set -eu
python3 -B audit_grid.py
python3 -B audit_rules.py
g++ -O2 -std=c++17 -I../src Rules.cpp -fopenmp -lgmpxx -lgmp -o local_rules
./local_rules > local_rules.txt
cmp rule.txt local_rules.txt
g++ -O3 -std=c++17 -I../src FullDegree.cpp -fopenmp -lgmpxx -lgmp -o local_full
./local_full ../data/alpha129.txt > local_full.txt
cmp full.txt local_full.txt
python3 -B make_table.py
python3 -B make_rules.py
python3 -B make_totals.py
git diff --exit-code -- Table129.lean RuleNodes.lean GridBatch Rules129.lean Totals129.lean
lake env bash replay.sh
~~~

The [Python audit](audit_grid.py) uses exact fractions for all comparisons, checks the two inputs against each other and rejects six changes to each including $D+1$, a doubled row bound and reversed price endpoints. [RgControl](RgControl.lean) executes the rational predicates on a 17-board and rejects a $10^{-60}$ perturbation of one label. [DgTight](DgTight.lean) checks diagonal multiplicity on the singleton board. An attempted use of the conditional theorem as an unconditional one is required to fail in [Check129](Check129.lean).

The [local replay record](board-checks.txt) combines the successful module runs in dependency order. The new files were checked twice with separate output directories and shared dependencies. The batches keep large integer powers out of a single kernel invocation.

An independent AI reading of the initial target before seeing the proof checked the ordinary count, root normalization and the two decimal conventions. Small-board checks gave $1,1,0,0,2,10,4$ for orders zero through six. The zero-label test on the real trial fails both the dual band and a main diagonal. This reading did not cover the later numerical transfer. There has been no human mathematical verification, external certification or submission.
