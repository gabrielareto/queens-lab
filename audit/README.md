# Lean verification and provenance

The report covers the three threshold targets in [Challenge](../lean/Challenge.lean), the three targets in [BandsListChallenge](../lean/BandsListChallenge.lean) and the [order-11 witness](../results/width/lean/README.md). The five/six result keeps its base and anchor assumptions. The list results are finite inequalities. The order-11 certificate does not prove minimality or an asymptotic law. See [thresholds](../lean/README.md), [the two follow-ups](../lean/pair-review.md), [credits](../CONTRIBUTIONS.md) and [width contributions](../results/width/CONTRIBUTIONS.md).

### Formal comparison

The first two groups use the existing comparator configurations. The [third](WidthChallenge.lean) fixes the order-11 definitions and three claims in a declaration file using only Std. The paired comparison shares the definitions imported through Queens.Score.

The workflow uses the SHA-256 checked Linux release of Lean 4.37.1, with its own Lake, Comparator and matching checkers. It builds in fresh directories. The project build and exports run in a read-only-permission Actions job. These are trusted inputs, outside Comparator's own sandbox. The verification job has no signing permissions. A separate job signs the report without checking out project files and verifies the signature against the workflow and source revision.

- A pull request gets a quick build, statement printout and transitive axiom audit of the selected roots. It has no signed report.
- A relevant push to main or a manual run on main also compares separately prepared exports. The full check requires matching statements, the axiom audit and all six checker results from `lake comparator --paranoid` with its sandbox. Missing or inconclusive results fail the job. The accepted axiom set is a subset of `propext`, `Quot.sound` and `Classical.choice`.
- [scope.json](scope.json) lists the exact targets. Fixed challenge files have intentional holes and never enter proof builds. The checks detect drift against formal statements. If a target, a trusted definition or the comparator settings change, review the change of meaning separately. A simultaneous change to both sides can pass. Neither the common Lean export nor six checker passes establishes independence of the mathematics.

The frozen questions were adapted from the sources indicated in the files. They share the original development's AI provenance. These are regression checks. They do not represent a new human review, a check of every theorem in the source files, a Palomar submission or a re-evaluation of the wider mathematical claims.

## Reproduce

From a clean checkout of the exact revision with Python 3.12 and the Linux Lean 4.37.1 distribution on PATH, plus working bubblewrap for the full check, write the report outside the checkout.

```sh
python3 -B audit/run.py full ../report.json
```

Local runs produce unsigned reports. The [workflow](../.github/workflows/verify.yml) runs on changes to the listed inputs or by manual request. Only successful runs from `main` on this repository can proceed to the separate signing job. Pull requests cannot sign. The GitHub badge tracks workflow status and may refer to a different revision than a paper. Read the report for the mode, inputs and exclusions.

## Verify the published evidence

Open the [exact run](https://github.com/gabrielareto/queens-lab/actions/workflows/verify.yml), check both jobs and download its **evidence** archive. Keep the report and bundle together before the workflow artifacts expire. For a citable release archive them with the paper. Do not rely on the badge, the raw report or a previous verification log.

Use a current [GitHub CLI](https://cli.github.com/manual/gh_attestation_verify) from the extracted evidence directory. Set `REV` to the expected full commit ID obtained separately from the work being cited.

```sh
gh attestation verify report.json --bundle bundle.json \
  --repo gabrielareto/queens-lab --source-digest "$REV" --source-ref refs/heads/main \
  --signer-workflow gabrielareto/queens-lab/.github/workflows/verify.yml \
  --deny-self-hosted-runners
```

Match the source, revision, report and requested scope. The signature authenticates the report's origin and bytes. It does not certify the underlying mathematics, establish authorship, imply human review or constitute a registry entry. Verification infrastructure by OpenAI ChatGPT via Codex at Gabriel Arellano's request.
