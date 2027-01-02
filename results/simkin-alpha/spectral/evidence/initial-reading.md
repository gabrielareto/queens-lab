# Independent readback of SpectralA.Claim

I read the declarations in `formal_a/package/Target.lean` at SHA-256 `3530b43e31351122efe178464622417383426159998965b9095835e508cb16b0`. This is a mathematical check of that version only. I did not run Lean or compare a source text.

**The unrestricted implication fails.** The file defines a proposition for given real linear maps \(J,R:E\to E\), \(T:E\to F\), \(A:F\to F\). The real normed space \(E\) and real inner product space \(F\) have no dimension or completeness restriction. Writing \(B=RJ\), the antecedent requires symmetry of \(A\) and, for all relevant vectors,

\[
\begin{aligned}
\|v\|^2/24 &\le \langle Av,v\rangle\le 4\|v\|^2,\\
\|TBx-ATx\|&\le\|Tx\|/40,\qquad \|Bx-x\|\le32\|Tx\|,\\
\|Tx\|&\le24\|x\|,\qquad \|TRb\|\le4\|b\|,\qquad
\|b\|/10\le\|Rb\|\le10\|b\|.
\end{aligned}
\]

The conclusion requires both bijectivity of \(J\) with \(\|x\|\le7690\|Jx\|\), and the following residual guarantee. For every integer \(j\ge0\), \(\|b\|\le1303\), set \(N=240(j+132)\), \(\tau=\min(10^{-31}2^{-j},\|b\|/4096)\), \(\delta=\tau/(4\cdot10^9)\). Every sequence starting at zero and satisfying

\[
d_{i+1}=d_i-\tfrac14R(Jd_i+b)+e_i,\qquad\|e_i\|\le\delta\quad(0\le i<N)
\]

must satisfy \(\|Jd_N+b\|\le\tau\). For \(b=0\) the first \(N\) updates are exact and zero. Later terms are unrestricted. The claim neither supplies data satisfying the antecedent nor establishes a computational implementation.

## Separating witness

Replace bijectivity by injectivity, retaining every other condition. This weaker version holds even on the following example where the original fails. Let \(E=F\) be finite-support real sequences on \(\mathbb N\) with the Euclidean norm, \(R=T=I\), and \(J=A=I+(S+S^*)/4\), where \(S\) shifts right and its adjoint shifts left. Both shifts have norm at most one. Thus \(A\) is symmetric with quadratic form between \(1/2\) and \(3/2\) times the squared norm. Interpolation is exact, \(\|Bx-x\|\le\|x\|/2\), and the remaining inequalities follow from the identity maps. If \(x\ne0\) ends at coordinate \(n\), \(Jx\) ends at \(n+1\) with value \(x_n/4\). The first unit vector has no preimage.

## Effect of a finite-dimensional theorem hypothesis

The following argument proves the weaker version in general. The lower bound, Cauchy–Schwarz and interpolation give \(\|Tx\|\le60\|TBx\|\le240\|Jx\|\). Hence \(\|x\|\le(10+32\cdot240)\|Jx\|\), proving injectivity. **Finite dimension of \(E\) suffices** to infer surjectivity here. The theorem must actually quantify this hypothesis.

For the residual bound, symmetry and the quadratic bounds give \(\|Av\|\le4\|v\|\) and \(\|(I-A/4)v\|\le(95/96)\|v\|\) by polarization on unit vectors. Put \(z=R(Jd_i+b)\), \(V=\max(\|z\|,40\|Tz\|)\). Primes denote the next step. Then \(z'=(I-B/4)z+Be_i\), giving

\[
\|z'\|\le \tfrac34\|z\|+8\|Tz\|+769\delta,\qquad
\|Tz'\|\le \tfrac{239}{240}\|Tz\|+97\delta.
\]

Thus \(V'\le(239/240)V+3880\delta\) and \(V_0\le160\|b\|\). Since \((239/240)^{240}<1/2\), summing the geometric series gives

\[
\|Jd_N+b\|\le10V_N\le1600\,2^{-j-132}\|b\|+9\,312\,000\delta\le\tau.
\]

Each summand is at most \(\tau/2\), using \(2^{132}>3200\max(1303\cdot10^{31},4096)\) for the first. This part uses no completeness assumption.
