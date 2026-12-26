# Working across results and repositories

## Where a result belongs

Start in `results/<short-topic>/` when the result fits on a research note, has a reproducible check or resolves a precise obstruction. Keep closely related statements together when they share the proof. A change to a sequence number or a discussion moving elsewhere should never require moving the proof.

| Subject | Primary location |
|---|---|
| Connected coefficients, trees, cycles, original placement calculation | [q-queens-c9](https://github.com/gabrielareto/q-queens-c9) |
| The G2 deletion argument, asymptotic claims and related formal work | [green97](https://github.com/gabrielareto/green97) |
| Standalone results, comparisons, sequence data and counterexamples | [queens-lab](https://github.com/gabrielareto/queens-lab) |

A result can move to a dedicated repository if it acquires a separate review process, a co-maintainer with different access needs, or a substantial independent software toolchain. Leave a link in its old location to the new home and the last revision here. Do not maintain two editable copies.

## How to resume or contribute

1. Record the repository, result path, commit, last passed check and one remaining mathematical question. This is sufficient to move between discussions. Use a permalink to a commit for dependencies outside this repository.
2. Keep private explorations off the public remote. A public branch or pull request is visible. When ready for public review, use one focused change per result. Update the [sequence index](../SEQUENCES.md) and [overview](../README.md) together with the proof.
3. Put the proof, code, small input files, reproducible data and evidence limits together. If a data excerpt is needed to reproduce an earlier computation, identify the upstream revision, terms of use and any transformation. Keep correspondence, access credentials and third-party drafts out.
4. Run `python3 tools/check.py` and use `--full` for changes to finite searches. State what was recomputed and what was accepted as input. For code, account for the number of states, size of integers and any dependence on k. Include a test that would reject a plausible wrong result.
5. For an external handoff cite the commit, the particular statement and its verification scope. A public review copy, a peer-reviewed result and an OEIS submission are separate milestones. Record subsequent corrections with links to the affected revision.

## Minimal result note

```markdown
# Descriptive title
## Statement and domain
Definitions, conventions, precise range, and status of each claim.
## Proof or method
Dependencies, argument, finite checks, resource bounds, and one failure case.
## Reproduction
Commands, inputs, expected output and which steps need a fresh run.
## Limits and next question
What remains unverified and what observation could change the conclusion.
## Provenance
Named sources with permanent links, data rights, human and AI roles.
```

For numerical files, use UTF-8 and LF, integer indices, explicit offsets and exact integers. For a table, name the variables and the units of any score. For an OEIS candidate, record the last index consulted, the range already covered by related tables and any gap in corroboration. A sequence can point to multiple results. A single proof can support several sequences.
