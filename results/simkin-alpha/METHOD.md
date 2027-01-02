# From polynomial factors to an interval

This is the mathematical specification for the [program and saved experiments](README.md). The last interval test can be run on its own. Its validity is independent of the convergence of the iteration that finds the factors. A more precise computation would need a new test of its own witness.

## 1. Continuous problem

Use ordinary Lebesgue measure on $I=[-1/2,1/2]$, $S=I^2$ and $T=[-1,1]$. Write $P_\pm g$ for the pushforwards by $x\pm y$, as densities in the target variable. The integral on a fiber uses $dx$, with no arc-length factor. A feasible density $g$ has uniform axial marginals and nonnegative vacancies $g_\pm=1-P_\pm g$. By [Simkin, Remark 2.7, Definitions 2.8–2.9 and Theorem 2.24](https://arxiv.org/pdf/2107.13460v3#page=6), the rate is the infimum of

$$
J(g)=3+\int_S g\log g+\sum_\pm\int_T g_\pm\log g_\pm .
$$

Here $0\log0=0$. Each vacancy has mass one. Normalizing the uniform distribution on $T$ contributes two terms $\log 2$ which cancel in Simkin's convention. Densities suffice for finite entropy. See [the evidence record](PRIOR-ART.md) for the comparison with the step-density formulation.

For positive piecewise polynomials $A,H$ on $[0,1]$ set $a(x)=A(2|x|)$ and $h(t)=H(|t|)$. Put $F(x,y)=a(x)a(y)h(x+y)h(x-y)$. The folded residuals on the unit interval are

$$
r(u)=A(u)\int_0^1 A(v)H((u+v)/2)H(|u-v|/2)\,dv-1,
$$

$$
p(t)=H(t)\left(1+\int_0^{1-t}A(t+s)A(|t-s|)H(s)\,ds\right)-1.
$$

They measure the excess row mass and the excess of vacancy plus diagonal mass over one. The second formula uses the two halves of the diagonal with the change of variable $s=|2x-t|$. By symmetry the same residuals work for columns and for the other diagonal. Denote the integrals on $[0,1]$ of $r,r^2,p^2,H$ by $e,U,V,\mu$.

Set $D_0(v,w)=v\log(v/w)-v+w$. Expanding and using the projections gives

$$
J(g)-B=\int_S D_0(g,F)+\sum_\pm\int_T D_0(g_\pm,h),\qquad
B=5-e-4\mu+2\int_0^1\log A+4\int_0^1\log H .
$$

Indeed the two log-vacancy integrals cancel the diagonal contributions in $\int g\log F$, and $\int F=1+e$. Thus $B$ is a lower bound.

## 2. Simultaneous repair and upper bound

Take $\Delta=-r(2|x|)-r(2|y|)+e$ and $g=F+\Delta$. Integration in either variable gives the required marginal, and $\int_S\Delta^2=2U-e^2$. If $r_*,p_*$ bound the absolute residuals and $A_0,H_0$ are positive lower bounds for the factors, require

$$
a_0=(A_0H_0)^2-3r_*>0,\qquad b_0=H_0-p_*-3r_*>0 .
$$

These bound both cell densities and both pairs of vacancies from below, since the fiber lengths are at most one. For $R(z)=\int_0^z(r-e)$ and $0\le t\le1$, direct integration from $t-1/2$ to $1/2$ gives

$$
P_\pm\Delta(t)=-e(1-t)+\mathrm{sgn}(2t-1)R(|2t-1|).
$$

Extend evenly. Cauchy–Schwarz against $\mathbf1_{[0,z]}-z$ gives $R(z)^2\le z(1-z)(U-e^2)$. The three terms in $g_\pm-h$ have squared integrals at most $U/3$, $2V$ and $2e^2/3$ respectively, with the primitive first. Apply $(x+y+z)^2\le1.01x^2+202(y^2+z^2)$ and $D_0(v,w)\le(v-w)^2/(2\min(v,w))$. Summing both directions gives

$$
0\le\alpha-B\le U/a_0+\big(101U/300+202(2V+e^2)\big)/b_0.
$$

This repair concerns a single candidate with both diagonal factors present. It does not need a rate of convergence for the search.

## 3. Checking a dyadic profile

A file starts with a power-of-two denominator and the number $m$ of axial panels. It contains $m$ axial and $2m$ diagonal rows in that order. Each row gives the integer numerators in ascending powers of the local coordinate in $[0,1]$, including trailing zeros through degree $k$. The [checker](src/verify.hpp) bounds factors by their Bernstein coefficients and requires them to be in $(0,8]$. The working scale $L=2^B$ in this section is independent of the dual bound denoted by $B$ above.

In local coordinates the interior cuts are $y=x$ and $y=1-x$. Their order is fixed on each exterior half-panel. On each band the interior integrand has degree at most $3k$, the integrated residual at most $4k+1$, and its square at most $8k+2$. Both traces are allowed at a seam. The Legendre expansion and Cauchy–Schwarz give a sup bound $(4k+2)\sqrt{2M U}$ on each half-panel, with $M=m$ for rows. For diagonals replace $M,U$ by $2m,V$. The code rounds the square root upwards.

**Moment rules.** Integer tests check interior nodes, positive weights of total mass less than two and errors of at most $2^{24}/L$ on the shifted Chebyshev polynomials through degree $d$. Exact moments are zero for odd index $i$ and $1/(1-i^2)$ for even $i$. The recurrence error is bounded by $i^2/L$ per node by the second-kind formula. With Chebyshev coefficients bounded by twice the real supremum, the rule error on a polynomial of degree $d$ is at most $(2d+1)\|f\|_\infty 2^{24}/L$. This test applies even with full degree.

**Optional reduction.** [The degree selector](src/degree.hpp) tries integers $2\le R\le64$ and $\rho=2R-1$. Bound every centered piece on $|2z-1|\le R$ by the ceiling $G$ of the sum of maximal absolute centered coefficients times $R^i$. Every real affine map of $[0,1]$ into itself preserves that disk. At $z=(2+w+1/w)/4$, $|w|=\rho$, it contains the ellipse. The inner integrand is bounded by $G^4$ and the squared outer residual by $(1+G+3RG^4)^2$ since there are at most three bands per inner panel and their normalized lengths are affine. With either bound $M'$, Laurent coefficients give a uniform tail at most $2M'/((\rho-1)\rho^d)$. The code reduces $d$ only when $6M'L\le2^{32}(\rho-1)\rho^d$, including the weights of both exact and approximate integration. Use --full to keep $3k$ and $8k+2$ throughout.

**Rounding.** Local affine arguments use exact integer scales. Horner error is at most $(k+1)/L$ per factor. Telescoping the product with factors bounded by 9, then adding the rule and tail errors, costs at most

$$
8\cdot9^3(k+1)+(k+1)+(6k+1)8^4 2^{24}+2^{32}<2^{50}
$$

units of $1/L$ for a residual. Residuals are below $2^{13}$ in absolute value. For each of the four moments (two means and two mean squares) the analogous estimate is $2^{65}+(16k+5)2^{26}2^{24}+2^{32}<2^{70}$ for $k\le64$. With $E=2^{70}/L$, inflate the mean squares by $E$, use the mean estimate $\hat e\pm E$, and bound $e^2$ by $(|\hat e|+E)^2$. The mass check uses $1+e=2(1+\int p-\mu)$.

**Logarithms.** [The log routine](src/logs.hpp) bisects a centered piece $P$ until $\sum_{i>0}|P_i|4^i\le P_0/2$. Then $\log(P/P_0)$ is analytic and bounded by $\log2$ on the disk of radius 4. Truncate at $q=\lfloor B/2\rfloor+1$. The integrated tail is below $1/L$. The identity $P(\log P)'=P'$ yields coefficients in ascending order. Each directed rounding costs at most $1/L$ and old errors propagate with total multiplier below $1/2$. Each even coefficient contributes at most $3/L$ error after integration. Normalize $P_0$ by powers of two and use the odd series for $2\operatorname{atanh}((x-1)/(x+1))$ on $[1,2]$, including for $\log 2$. The argument is at most $1/3$. The routine allows $(4q+1)/L$ for this series including its tail and reverses the endpoints for negative multipliers. Finally the strict tolerance comparison uses rational numbers.

## 4. Which corrections are accepted

For one stage freeze $J=E_N'(s)$ at the exactly lifted seed $s$, where $E_N$ samples the two residuals at $n=k+1$ interior Chebyshev nodes on each panel. Restart after a mesh change. At stage $j\ge1$ let $b=E_N(v)$. A nonzero residual requires

$$
\|Jd+b\|_\infty\le\tau=\min(10^{-31}2^{-j},\|b\|_\infty/4096).
$$

An absolute test alone can accept $d=0$ at very small residuals. The relative test rules this out. The [implementation](src/mixed.hpp) bounds the right side from below and the left side from above. It can stop proposing updates and proceed to the full interval check. An unresolved lower bound never permits an update. With $r_d$ the maximum panel sum of absolute Chebyshev coefficients of $d$ and $a$ the sum of previous radii, the implemented upper bound is

$$
\|E_N(v+d)\|_{\rm upper}+768r_d(a+r_d/2).
$$

On the convex hull of $s,v,v+d$ each factor stays within the checked bounds. Differentiating a product of four factors twice costs at most $12\cdot8^2=768$ in uniform norm. Integration of the Taylor error along the step gives the display. This tests the **actual dyadic correction**, independently of the projected GMRES residual. The root brackets are checked by signs and disjointness. For degree $4k+1\le257$ the change at a root within $1/L$ is bounded using $|T_i'|\le i^2$ and the half-panel scaling. The allowance $2^{52}/L$ includes that displacement, the inner rule and signed rounding.

GMRES and fast Richardson use matrix-vector products on $3m(k+1)$ unknowns. At 64/53 there are 10,368 unknowns. One dense double matrix would need about 820 MiB. The production solver retains a bounded Krylov basis and local transforms. Dense comparisons are restricted to small tests. Diagnostic evaluations at extra nodes only decide whether to attempt verification.

**Reserve.** With $R$ the inverse diagonal scaling $s/(1+E_N(s))$ acting pointwise, restart at zero and iterate $d\gets d-R(Jd+b)/4$. After rejection the fast variant can spend the remaining budget on [directed steps](src/directed.inc) from zero. The latter uses $E_N(v+d)$ with the Taylor allowance above. Put $\delta=2^{52}/L$, $t=768r_d(a+r_d/2)$ and let $h$ bound this nonlinear residual. The checked inverse is at most 18 with error at most $64\delta$. Before interpolation the increment error is bounded by
$(64\delta(h+\delta)+18(\delta+t))/4+1/L$.
An exact cosine interpolant returns its data at the exact nodes. Thus evaluation at these nodes adds at most $n(2\max|w|\cdot4n^2/L+1/L)$ for nodal increments $w$, using the recurrence and root displacement. This total must be at most $\tau/(4\cdot10^9)$ at **each** directed step. All variants still require the final defect test.

The [Lean statement](spectral/SpectralATarget.lean) gives analytic hypotheses under which $240(j+132)$ such steps suffice for $\|b\|\le1303$. This is a sufficient bound under those hypotheses. The bounded implementation may stop earlier or fail. The [finite algorithm](finite/AnyTolerance.lean) has a separate proof for every positive rational tolerance. None of these facts imply a complexity bound for the executable as a function of the number of requested digits.
