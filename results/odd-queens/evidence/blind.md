# Independent reading of the printed statements

The strongest unconditional board claim is a **lower bound for each colour**. The upper bound on the surplus is conditional. This reading uses only `expanded.txt`. The printout gives types, without proof terms or an axiom audit.

## Exact content of `entry_bound`

There exists a single greatest real zero $t$ of
$$
 P(z)=z^6+134z^5-1101z^4+556z^3+3703z^2-1698z-27.
$$
Put
$$
\begin{aligned}
D&=7t^6+450t^5-2357t^4+2312t^3+1345t^2-186t-3,\\
\xi&=\sqrt{D/(12t^2P'(t))},\\
\kappa&=-\frac{(t^2-1)(t^4-46t^3+120t^2-26t-1)}{2D}.
\end{aligned}
$$
The printed slope is the derivative. The statement includes $t,D,P'(t),\xi>0$. It gives no separate sign assertion for $\kappa$.

For every odd natural $n\ge N=5\cdot10^{28}$ (first eligible size $N+1$), let
$$
 X=\sqrt n,\quad T=\frac{7n^2}{48}-\frac{n}{24t}-\xi\kappa X,\quad
 h_0=16600+\frac{31X}{10^{12}}.
$$
Then $h_0\ge0$, $X\ge10^9(h_0+200000)$, and there exist two finite subsets $W,B$ of $\{0,\ldots,n-1\}^2$, each of size at least $\lceil T-h_0\rceil$. For every cross-colour pair the four respective values $i,j,j-i,i+j$ differ. This excludes overlap. Same-colour alignments are unrestricted. Differences are signed integers, so reversing both differences as in `OnLine` preserves the condition. The bound uses real arithmetic. The sets may vary with $n$ and need not be equal in size.

Independent arithmetic checks give $P(6)=-95067,\ P(7)=86528$ and all nonconstant coefficients of $P(6+x)$ positive, so $6<t<7$. The scale inequality reduces to $969X\ge216600\cdot10^{12}$, which holds already at $N$ by squaring. A board refutation requires an eligible odd $n$ where **every** admissible pair falls short in at least one colour.

## Consequences and missing premises

The expanded `Coexist` confirms the same two finite sets on the same board of side $n$, with exact natural counts $w,b$. Write $C_n(w,b)$ for this condition. Then $M=\max\{m:C_n(m,m)\}$. The expanded `a` gives $a=0$ if $M=0$, otherwise $a=\max\{k:C_n(M,k)\}$. These suprema are maxima since the board is finite and the empty pair is feasible. Trimming to the smaller colour gives $M\ge\lceil T-h_0\rceil$ in the stated odd range.

- For any $n$, `gap_iff` makes failure of $a\le M+2$ equivalent, by deletion, to $M>0$ and $C_n(M,M+3)$. A witness must establish optimality too, e.g. exclude $C_n(M+1,M+1)$. At $n=2$, $M=a=0$ yet $C_2(0,4)$ holds, explaining the guard.
- `DaviesSurplusAt` demands the guarded cap for every greatest root and every real $h$ with $0\le h,\ T-h\le M,\ X\ge10^9(h+200000)$. It holds vacuously for $n<4\cdot10^{28}$, where the scale test is impossible. In the large odd range $h_0$ supplies a test, so this premise is equivalent to the gap there.
- `surplus_of_packing` requires a relation on natural pairs. Under the test, positivity and a surplus of three, it must supply a related pair with $w+b\ge2M+2,\ w+2b\ge3M+3$. Every related pair must allow equal counts $\min(\lfloor(w+b)/2\rfloor,\lfloor(w+2b)/3\rfloor)$, hence at least $M+1$ for the supplied pair, a contradiction. Neither packing obligation is discharged here.
- Assuming the surplus premise throughout the large odd range, the all-positive gap reduces to every positive even size and every positive odd size below $N$. Neither range is settled here. `transport` requires both external functions to agree pointwise with the model on positive inputs.
