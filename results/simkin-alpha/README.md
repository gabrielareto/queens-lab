# Computing the n-queens constant to a prescribed tolerance

[Research note](paper/main.tex) · [Copyable values and absolute errors](paper/anc/alpha.json)

Run `pdflatex main.tex` twice in `paper/` to build the note. For decimal or rational arithmetic, read the strings in the JSON file directly. Converting them to double precision discards most digits.

For the ordinary board let $Q_n$ count all permutations of $n$ columns with distinct sums and distinct differences of row and column indices. Rotations and reflections are counted separately when they give different solutions. Define $\alpha$ by $Q_n^{1/n}/n\to e^{-\alpha}$. All logarithms are natural.

**Computational result, 2 January 2027.** The [outward endpoints](evidence/128.bounds) differ by $1.45425\times 10^{-129}$. Their common prefix has **129 significant digits**, counting the units digit. Truncation gives

~~~text
1.94400102260000149077907968640643615844077869593230107492567634699201175166418460701286627306834922594922011724503140696455606094
~~~

Both endpoints round to the same 129-digit number, ending in **6095**. Neither convention fixes 130 digits. The claim that the interval contains $\alpha$ uses Simkin's variational principle, the [continuous estimate and error analysis](METHOD.md), and the numerical checker. **There is no end-to-end Lean proof of these digits.** The result does not estimate the finite-board error in the counting asymptotic.

The rounded value and a bound on its absolute error are

~~~text
1.94400102260000149077907968640643615844077869593230107492567634699201175166418460701286627306834922594922011724503140696455606095 +/- 3.58187e-129
~~~

To retain the entire interval, use the midpoint and radius instead. The extra midpoint digits locate the centre of the interval.

~~~text
1.944001022600001490779079686406436158440778695932301074925676346992011751664184607012866273068349225949220117245031406964556060947145255 +/- 7.27125e-130
~~~

**Finite route to the prefix.** [Three](finite/Three.lean) reduces the numerical test to two mean squares and one price band. The [local transfer proof](finite/TRANSFER.md) checks how the 704 piece values and their error allowances imply the digits. Lean now proves [both logarithmic grid means](finite/LOG-VERIFICATION.md) for all 384 oriented pieces. [The remaining hypothesis](finite/LogDone.lean) concerns three residual moments in CellTests. The [axiom reports and controls](finite/log-checks.txt) state the exact scope.

[Prior work and numerical comparisons](PRIOR-ART.md) · [Verification of the rate](finite/Audit.lean) · [Formalized spectral estimates](spectral/README.md) · [Arithmetic audit](verify.py)

## Obtain or check an interval

Use a C++17 compiler with OpenMP, GNU Make, GMP with C++ bindings and Python 3. Run in this directory. The first command after the build verifies an existing polynomial without using Newton's method. The second generates a new witness from a less precise starting profile. Choose a fresh output name each time.

~~~sh
make
./alpha 1e-128 --check data/alpha129.txt --threads 4 --exact
./alpha 1e-128 --threads 4 --exact --save local.txt
~~~

The input is a positive rational such as `1/1000000` or `1e-75`. Success requires the **width** after outward decimal rounding to be strictly less than the tolerance. The optional exact line records two rational endpoints before decimal expansion. The diagnostic estimates on standard error do not authorize success. Exit codes are 0 for success, 2 for an unmet request or budget and 1 for invalid input or a failed check. Treat every nonzero exit as lack of a usable result.

| Option | Role and limits |
|---|---|
| --seed FILE | Start from a saved profile. Without it the program chooses an included 4-, 16- or 32-panel axial seed. |
| --check FILE | Recheck a profile directly. Add --full to disable the reduction of moment degrees. |
| --solver auto | Try matrix-free GMRES. Rejected proposals trigger Richardson from zero, then a directed variant if budget remains. |
| --solver richardson / --solver directed | Start with the fast reserve or its more expensive per-step audit. |
| --gmres-cap / --reserve-cap | 1–28 and 0–40000 iterations respectively. Defaults 28 and 384. The latter is also capped at $240(j+132)$ per correction. |
| --threads / --solver-mib | 1–16 threads and a workspace estimate in MiB, defaults 4 and 32. The estimate excludes parts of the process and is not an RSS ceiling. |
| --steps / --max-panels | At most 8 generation stages, at most 256 axial panels in generated meshes. Defaults 4 and 64. Degree at most 64. |
| --bits | Verification precision 192–672 bits, subject to the witness denominator. The generator chooses its own precision up to 512 bits. |

At most six corrections are tried at a stage. Requests below $10^{-160}$ return unmet. These are engineering limits. This release has been exercised on the target problem through 64 axial and 128 diagonal panels of degree 53. Larger layouts were tested only on synthetic data. Changing a limit is not evidence that a tighter request will succeed.

## Reproduce the checks

~~~sh
python3 -B verify.py
python3 -B finite/audit_pieces.py
make test facts
python3 -B controls.py
./facts data/alpha129.txt > local_facts.txt
cmp local_facts.txt evidence/facts.txt
~~~

The first step checks the [digests](SHA256SUMS), arithmetic of the saved rational bounds, rounding, overlap and recorded acceptance decisions. It does not recompute the integrals. The compiled tests compare Jacobian products with dense references and directional differences, corrupt rules and inputs, test both correction paths and force a failure. The Python control evaluates four moments by exact polynomial integration on 48 small synthetic profiles. See [test output](evidence/tests.txt) and the [clean rerun](evidence/recheck.txt). The facts program reuses the C++ verifier. Its output is evidence for numerical hypotheses, not a proof term.

To repeat timings on Linux use a fresh output directory for each repeat. The two commands below can share one because the names are disjoint. The directed test is relatively expensive.

~~~sh
THREADS=4 python3 -B benchmark.py 128 r128
THREADS=2 python3 -B benchmark.py 75 106 r106 f55 directed fail
~~~

| Absolute tolerance | Attempt | Threads | Wall seconds | CPU seconds | Peak KiB | Outcome |
|---|---|---:|---:|---:|---:|---|
| $10^{-55}$ | [GMRES limited to 1](evidence/f55.run) | 2 | 12.421 | 24.51 | 8832 | Rejected, recovered after 217 reserve steps |
| $10^{-55}$ | [Both limits 1](evidence/fail.run) | 2 | 4.688 | 9.17 | 8704 | Unmet, empty standard output |
| $10^{-55}$ | [Directed](evidence/directed.run) | 2 | 456.505 | 745.09 | 8704 | 412 steps checked |
| $10^{-75}$ | [Automatic, 4-panel start](evidence/75.run) | 2 | 24.862 | 48.97 | 8832 | Success |
| $10^{-106}$ | [Earlier code](evidence/previous106.run) | 2 | 96.675 | 191.46 | 8704 | Historical comparison |
| $10^{-106}$ | [Automatic](evidence/106.run) | 2 | 117.072 | 221.98 | 8832 | Success |
| $10^{-106}$ | [Richardson](evidence/r106.run) | 2 | 174.053 | 299.48 | 8704 | Success |
| $10^{-128}$ | [Automatic](evidence/128.run) | 4 | 166.025 | 628.52 | 9756 | 2 corrections, 32 GMRES steps |
| $10^{-128}$ | [Clean repeat](evidence/repeat128.run) | 4 | 149.773 | 580.68 | 10512 | Same witness and output bytes |
| $10^{-128}$ | [Richardson](evidence/r128.run) | 4 | 480.079 | 1667.64 | 10144 | 5 corrections, 998 steps |

Single runs on shared x86-64 Linux, Intel Xeon Platinum 8573C, GCC 14.2, GMP 6.3, OpenMP. CPU time sums user and system time across threads. At $10^{-106}$ the new automatic run cost 16% more CPU time than the archived earlier run. At $10^{-128}$ the forced fast reserve used 2.65 times the CPU time of the first automatic run. These figures are observations, with variable machine load. The automatic and reserve paths agree on both printed decimal endpoints at the last two tolerances. The rational intervals overlap. Their witnesses need not be identical. A [previous full-degree check](evidence/legacy-full.txt) on [a different profile](data/D.txt) gives the same outward endpoints at the highest precision. The checks share analytic assumptions and arithmetic components.

## What Lean covers

**Arbitrary precision by exhaustive search.** [IndependentTarget.audited](finite/Audit.lean) identifies a unique exponential rate for ordinary permutations and encloses it under any positive rational tolerance using [QueenGrid.compute](finite/AnyTolerance.lean). With $d=\lfloor13/\varepsilon\rfloor+1$ the width is $13/d$. Its board size is $1224+2^{760}d$ before rational enumeration. This proves computability. It is impractical and is never called by the C++ code.

**Finite numerical implication.** [AlphaBoard.conditional_digits](finite/Check129.lean) reduces the digit claims to a statement about one finite board and one table of 10,368 integers. [Totals129](finite/Totals129.lean) separates the arithmetic checks from the remaining estimates. This route uses the formalized finite approximation directly and does not require Transport's variational identification.

**Earlier continuous implication.** [Cert](finite/Cert.lean) and [Transport](finite/Transport.lean) prove entropy and repair estimates, a conditional bound on a variational infimum and the decimal implication. The missing links are the specialization to the actual functions and measures, feasibility and balance, the integral estimates from the witness, and the formal identification of that infimum with the rate in Audit. A true comparison in Python cannot instantiate these hypotheses in Lean.

**Conditional local convergence.** [The spectral package](spectral/README.md) proves stability, a finite reserve bound and local convergence given explicit assumptions. The early [blind reading](spectral/evidence/initial-reading.md) exposed a missing finite-dimensional assumption. The current statement includes it. Instantiation of the analytic bounds for the coupled queen equations, inter-level approximation and validation of the implementation remain outside this check.

Use Lean 4.37.1 and the pinned Mathlib dependency in each directory. With dependencies prepared run the following.

~~~sh
(cd finite && lake env bash replay.sh && JOBS=2 lake env bash replay_logs.sh)
(cd spectral && lake env bash build.sh)
~~~

The [initial finite check](finite/checks.txt), [board reduction](finite/board-checks.txt), [local transfer](finite/transfer-checks.txt), [logarithm proofs](finite/log-checks.txt) and [spectral reports](spectral/evidence/replay.log) come from local builds with a shared compiler and Mathlib cache. They are separate from CI badges for other results. The [provenance map](finite/SOURCES.md) identifies reused proofs. No external certification or human mathematical verification is claimed.

Gabriel Arellano directed the work. OpenAI systems developed the analysis, code and formalizations and carried out the checks. See [contributions](../../CONTRIBUTIONS.md). Code and Lean files are under the [Apache License 2.0](LICENSE-code), subject to the included notices. Text is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
