# Target35 independent reproduction supplement (18 December 2026)

**Reviewers: [start here](START_HERE.md)** for exact checkout and reproduction commands, the manuscript, and permanent original evidence.

The frozen mathematical manuscript and input package in `target35/` remain unchanged from
`0f1078ed21dfeedd18785dd97500c6de8c196d77`. This supplement provides a focused fresh
computational replay for the first new even host order, 28, and a full-run evidence wrapper.
It neither asserts a new Lean proof nor anticipates an external referee verdict.

## Reproduce

Use Linux, Bash, Python 3.12 (including venv), GCC/G++ with UBSan, GNU coreutils,
tar, unzip, find, flock, and the native Z3 runtime for the historical certificate checker.
See [START_HERE.md](START_HERE.md#2-independent-fresh-reproduction) for the explicit native Z3 installation and C API preflight. The NetworkX wheel is vendored. Allocate enough disk space for multiple extractions
and generated ledgers (20 GiB of free space recommended). From a fresh checkout
of the audit branch, run:

```bash
bash review35/run-review.sh 28 "$HOME/target35-order28-review"
bash review35/run-review.sh full "$HOME/target35-complete-review"
```

Each command requires a new directory and captures the pinned source revision,
environment, top-level log, actual exit code, inner stage logs and SHA-256 manifest.
For a long full run, the original `target35/review.sh full` supports resuming your own
work directory. The wrapper deliberately starts fresh. See `target35/REVIEWER.md`.

The decisive full-run acceptance criteria are exit code 0, the exact global
branch/premise gate, and the terminal line `NEW SELECTED REGENERATION ASSEMBLY PASSED`.
An interrupted run or a receipt-only pass does not satisfy these criteria.

A separate clean-checkout Actions run of the frozen revision is available at
https://github.com/bmr3/Erdos580Public/actions/runs/50404660300 .
The workflow is pinned to the original package and uploads its log, exit code,
environment, commit and stage logs. The run subsequently completed successfully; see [the verified run evidence](FULL_REPLAY_RESULT.md) for actual logs, exit code and scope.

## Order 28

The focused run re-extracts the original archives and independently enumerates the
3159 unlabelled trees with NetworkX. It checks exact isomorphism-class equality
and independently recomputes the 1016 screening pairs. A separate stack-based
certificate interpreter and C++ search for actual embeddings or longer cycles
recheck the 239 certificates, 11699 proof nodes and 519281 graph clauses.
The independent core/path checks reproduce the 299 outstanding pairs.

The two selected profile families are then freshly run using the independently
written historical audit engines `phase5/profile_1_14.cpp` and `phase5/profile_2_14.cpp`.
The short-template and chord obligations are also rerun from empty outputs.
For the short templates, the supplementary checker explicitly verifies that each
possible block exceeding the circumference has a minimum density sufficient
to apply Theorem 2.2 of arXiv:1704.02866 (odd threshold, with the H(n,k,2)
alternative ruled out by edge counts). Finally the new independent branch
assignment covers all 1016 x 12 = 12192 branches. The recorded acceptance is in
`order28-local.log`; `order28-local.exit` contains the observed exit code 0.

This is a complete focused computational coverage check under the manuscript's
mathematical reductions. It has independently written inventory, refutation,
witness and coverage checkers, and reuses the package's profile, template
and chord engines. It is not a fully independent implementation of every
positive-producing engine. It is not a substitute for reviewing the mathematical
reductions or for the full order-28-through-35 run.

## Referee checklist

- Check the exact theorem statement and the Target27 dependency.
- Review the [engine-to-lemma contracts](ENGINE_CONTRACTS.md) for the exact decisions trusted in the selected proof, then the mathematical reductions in the paper and proof-to-code audit,
  including equality cases, cycle geometry, profile masks, and stability hypotheses.
- Check the fresh order-28 proof coverage and limitations above.
- Check the actual exit code and terminal gate of the full run, and inspect
  generated stage logs if any discrepancy occurs.
- Distinguish external verification from evidence supplied by the author.

### Clean GitHub Actions result

The focused run succeeded independently on an Ubuntu runner:
https://github.com/bmr3/Erdos580Public/actions/runs/50406343250 .
Download the `order28-review-evidence` artifact (ID 17274842796) for logs,
exit code, manifests and environment. It executed supplement commit
`1344ceda117f7a90913d1bcbae089690caf4aef2`.

A subsequent local coverage-gate refinement eliminates reliance on the
whole-pair path edge bound for the final branch union: the fresh profiles
cover those 130 branches too. The stricter gate rechecked the freshly
generated ledgers, validated the original certificates again and passed
all 12192 branches, as recorded in `strict-gate.log` and
`strict-gate.exit`. This is the version now supplied in `check28.py`.
The earlier clean-run logs are retained unchanged.

## Full-run follow-up

The original full Actions run remains the decisive test. A second workflow,
`.github/workflows/target35-full-audited.yml`, is prepared for a later clean retry
if needed. It checks that the entire original target35 directory is unchanged,
records nested stage logs, and preserves partial logs on timeout. It can be
triggered by updating `review35/REPLAY_REQUEST.txt` on the audit branch. It was not launched concurrently with the original full workflow; that workflow completed successfully, so no retry was needed.

The committed `order28-actions-excerpt.log` preserves relevant lines of the
successful focused Actions log, including the artifact digest, even if the
artifact expires. For all details consult the run and artifact linked above.

### Refined clean Actions result (current focused checker)

The stricter order-28 checker, including fresh geometry/header and density
checks, also passed from a clean checkout of supplement commit
`b02b62216c7174bbffc86b6cc68453f0e37871f6`.
Run: https://github.com/bmr3/Erdos580Public/actions/runs/50407622575 .
Artifact: https://github.com/bmr3/Erdos580Public/actions/runs/50407622575/artifacts/17275697600 .
The job log reports all 12192 branches covered, including 2017 fresh profile
branches, and the artifact contains the process exit code, full log, environment,
stage logs and source manifests. See `order28-strict-actions-excerpt.log` for
preserved relevant output. This supersedes the earlier focused replay; both
are retained as evidence. The complete Target35 full workflow is separate.

## Full regeneration completed (18 December 2026)

The clean original full run succeeded, with actual exit 0, all 1,211,478 branch identities, all 225,953 selected fresh premises and the final `NEW SELECTED REGENERATION ASSEMBLY PASSED` gate. The refined order-28 run also succeeded. See [FULL_REPLAY_RESULT.md](FULL_REPLAY_RESULT.md) and [REVIEWER_SUMMARY.md](REVIEWER_SUMMARY.md) for permanent, digest-checked original Actions evidence, scope and reviewer-facing summary. This records successful computational replay, not an external reviewer verdict.

## Supplemental reference check (22 December 2026)

See [the independent conditioned-profile reference](semantic_recheck/README.md) and its actual logs: all 56 selected conditioned mode-2 jobs (135 premises) passed, as did 20 stratified mode-1 jobs (48 premises). The full-regeneration evidence and frozen sources are unchanged. The secondary reference shares the audited geometry table and does not establish correctness of every other engine.
