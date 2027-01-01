# A uniform entry bound for peaceable queens on odd boards

[Read the paper](OddQueens.pdf) · [TeX source](OddQueens.tex) · [Lean package](https://github.com/gabrielareto/queens-lab/tree/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4) · [Signed preflight](evidence/mechanical-report.json) · [AI review](evidence/scope.md)

For every odd side $n\ge5\cdot10^{28}$ we give a **single placement** with at least $T(n)-h$ queens of each colour, where $h=16600+31\sqrt n/10^{12}$. No line is shared across colours. A fixed unimodular basis in nine coordinates controls the loss in both counts. In particular $\sqrt n\ge10^9(h+200000)$ throughout this range.

This answers part of the threshold question in [Jason Davies, *Peaceable Queens on Odd Squares*, Hexagon 2612.03110v1 (2026), §10](https://hexagonmath.org/pdf/2612.03110v1#page=36). His Theorem 1.4 gives several conclusions together from $10^{168}$. His Proposition 8.3 uses $5\cdot10^{28}$ with an additional peak condition. The present construction gives a uniform witness for his test, with a worse asymptotic loss than his §6.2 estimate. It does not certify the running time or the doubling schedule of his solver. See the [priority check and limitations](evidence/scope.md#priority-and-limits).

## Where the proof ends

| Question | What the proof supplies | Source |
|---|---|---|
| Can two peaceable armies on one board reach the threshold? | **Yes** on the stated odd range. Theorem 1 includes the largest real root, positive scale and explicit loss. | [Comparator specification](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/Challenge.lean) and [proved solution](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/Solution.lean), `OddQueens.entry_bound` |
| Does this give Davies's test for the maximum common size $M$? | **Yes.** Attainment and trimming give equivalence for any real threshold. Algebraic parameters are identified separately. | [Bridge.lean](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/OddQueens/Bridge.lean), `parameters_iff`, `target_eq`, `entry_iff`, `min_iff`, `test_iff_board` and `uniform` |
| Is the integer program exact, and is the largest opponent against $M$ at most $M+2$? | **Written Corollary 2** for the same odd sides, applying an external theorem. The Lean certificate covers the quantitative input. | [Davies (4.5), p. 11](https://hexagonmath.org/pdf/2612.03110v1#page=11) and [Proposition 5.1, p. 14](https://hexagonmath.org/pdf/2612.03110v1#page=14) |
| What remains in Lean? | A conditional reduction for the gap, plus the two other ranges. There is no unconditional all-sizes proof here. | [Join.lean](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/OddQueens/Join.lean) and [compiling examples](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/Example.lean) |

## Connect another proof

Use Lean 4.37.1. In a separate client add this to `lakefile.toml`, update its dependencies, and import `OddQueens.Join`. The pinned project at the repository root on the proof branch is the authoritative source. Keep the two Comparator modules out of client imports.

```toml
[[require]]
name = "OddQueens"
git = "https://github.com/gabrielareto/queens-lab.git"
rev = "408a893d8cb2b8b7f25e4e8f56a60e99d596acd4"
```

Write $M=$ [A250000](https://oeis.org/A250000) at the given side. An excess of at least three, with $M>0$, lets us trim to $M$ and $M+3$. For the surplus bound there is no need to formalize the value formula first. To use `OddQueens.surplus_of_packing`, choose a predicate `packed w b` and prove two statements for that same predicate.

1. For **any** admissible loss and largest root, use the test to pack a hypothetical forbidden pair into one pair of natural counts with $w+b\ge 2M+2$ and $w+2b\ge3M+3$. Davies [§§4–5.4](https://github.com/jasondavies/peaceable-queens-odd/blob/fba941bc102544564ea50765f372f6a75a95ec51/paper/main.tex#L1066-L1188) supplies the written argument. In particular the packed data have to satisfy the admissibility and moment bounds. A bound for each of two different packings will not suffice.
2. For **every** packed pair, realize two armies of size $\min(\lfloor(w+b)/2\rfloor,\lfloor(w+2b)/3\rfloor)$ on the board of the given side. The written exchange is in Davies §5.3. His [Program.lean](https://github.com/jasondavies/peaceable-queens-odd/blob/fba941bc102544564ea50765f372f6a75a95ec51/lean/Program.lean) has useful arithmetic in `attain`, `transfer` and `surplus`. Its Lean 4.37.0 development would require adaptation and the connection to physical placements.

The score is then at least $M+1$, impossible. Supply this result or a direct proof of `DaviesSurplusAt n` to `large_odd_of_surplus`. For the all-sizes goal `all_iff_remaining` still requires the positive even sides and the positive odd sides below $5\cdot10^{28}$. See [Davies, *Peaceable Queens on Even Squares*, Theorem 1.1 and Table 1](https://hexagonmath.org/pdf/2612.03100v1#page=2) for independent progress on the even case. For [A308632](https://oeis.org/A308632), `OddQueens.a` respects the special value zero when $M=0$. The namespaces avoid collisions with [the Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/7015513b9c6aa44e39623c0c71906424d4e3ddb0/statements/oeis-a308632.lean). Use `transport` with equalities for other sequence definitions.

## Verification and reproducibility

**Passed, GitHub-hosted full Palomar preflight.** The [workflow at the cited revision](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/.github/workflows/palomar.yml) pins [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8). [Run 53208385351](https://github.com/gabrielareto/queens-lab/actions/runs/53208385351) accepted the solution with Lean, con-ron and NanoDa. The [report](evidence/mechanical-report.json) names one theorem and records no warnings. Its [attestation](https://github.com/gabrielareto/queens-lab/attestations/89913521) binds the bytes to the workflow and revision. The [bundle](evidence/bundle.json) is preserved. No Palomar registration or Hexagon acceptance is asserted.

From this directory, with a current GitHub CLI, Git, Python 3.10+ and elan, use a fresh checkout for the proof.

```bash
git clone --branch palomar-odd-queens --single-branch https://github.com/gabrielareto/queens-lab.git proof
git -C proof checkout --detach 408a893d8cb2b8b7f25e4e8f56a60e99d596acd4
python3 -B verify_evidence.py proof
python3 -B compare.py proof
cd proof
lake exe cache get
lake build Challenge Solution OddQueens.Join
lake env lean Example.lean
bash verify.sh
```

The [scope verifier](verify_evidence.py) checks the source hashes, project, commit, run, theorem, kernel outcomes and signature. A changed report and a valid bundle with the wrong source revision both failed verification. The [independent rational calculation](verify.py) can run on its own. It recovers the estimates, checks 512 vertices and both rays, and runs 48 diagnostic board counts. The [transcription check](compare.py) also compares the matrices to Lean and TeX. Finite tests alone give no universal conclusion.

Two clean local builds used a shared Linux host, compiler and Mathlib dependency cache. The [Lake build](evidence/lake.txt) used paths to pinned dependencies. A separate [temporary build](evidence/lean.txt) replayed all 20 library modules and Solution with leanchecker. Its axiom inspection includes the conditional lemmas. Challenge has one intentional placeholder. The proved modules have none. Local Comparator matched the statements and axiom lists but its nested sandbox could not start the kernel processes. [Direct replay](evidence/replay.txt) accepted the exported solution with both independent checkers. The GitHub workflow separately completed the sandboxed preflight. The statement reviewers used the [elaborated types](evidence/expanded.txt), a [blinded reconstruction](evidence/blind.md) and [comparison with Davies](evidence/scope.md). The final manuscript and interface were rechecked after the module port.

## Contributions and reuse

Gabriel Arellano chose the problem, requested integer quotas, prioritized a geometric construction, required independent audits and maintains the project. OpenAI systems developed the mathematical argument, basis, Lean formalization, computations, reviews and manuscript. The text is primarily AI-generated. The human maintainer reports no part of the proof personally checked and understood. Automated agents share some tooling. No human peer review is claimed.

The paper is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean package and supporting scripts are [Apache-2.0](LICENSE-code). [NOTICE](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/NOTICE) credits the board definitions by Sudharsan Rajendiran and extremum lemmas by Anton Nazarov. See [formalization.yaml](https://github.com/gabrielareto/queens-lab/blob/408a893d8cb2b8b7f25e4e8f56a60e99d596acd4/formalization.yaml) for structured provenance.
