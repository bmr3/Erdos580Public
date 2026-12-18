# Target35 full replay result — 18 December 2026

## Frozen package: full-mode acceptance

- Mathematical package revision: `0f1078ed21dfeedd18785dd97500c6de8c196d77` (unchanged).
- Workflow revision: `201872223ed10f30691e9ffb98bf1c34dfd4db58`.
- [Actions run 50404660300](https://github.com/bmr3/Erdos580Public/actions/runs/50404660300), [job 155515615862](https://github.com/bmr3/Erdos580Public/actions/runs/50404660300/job/155515615862): **success**.
- Executed `bash target35/review.sh full "$RUNNER_TEMP/t35"` from a clean checkout, with a new work directory; there are no top-level RESUME lines.
- Actual process exit code: **0**, read directly from the downloaded artifact, not inferred from the badge.
- Python 3.12.16 / NetworkX 3.6.1 / GCC and G++ 13.3.0 / Ubuntu 24.04 runner.
- Full regeneration step: approximately 36 min 54 s (22:47:47–23:24:41 UTC).
- [Original Actions artifact 17276367608](https://github.com/bmr3/Erdos580Public/actions/runs/50404660300/artifacts/17276367608). SHA-256: `c826086ca61f115b2b0cf506b181b7083f73760b421008b67ae40fe0f0428641`.
- Permanent verbatim downloaded artifact: [full-actions-artifact.zip](full-actions-artifact.zip); [complete stdout/stderr](full-actions.log); [original exit-code.txt](full-actions.exit). The ZIP digest matches GitHub, and all six internal SHA256SUMS checks pass. The ZIP contains the inner stage-log archives as well.

Actual fresh-conditioned and final assembly output:

```text
TOTAL 44176 225953 DONE 0 0
TOTAL 44176 225953 DONE 44176 225953
PASS exact regenerated conditioned domain 44176 225953
```

```text
ORDER 14 all 12192 identities; elementary 7399
ORDER 15 all 51545 identities; elementary 30499
ORDER 16 all 225736 identities; elementary 130399
ORDER 17 all 922005 identities; elementary 506251
PASS all 1211478 branch identities; selected fresh premises 225953 missing 0
Identity coverage only; relies on soundness and provenance of accepted historical computations.
NEW SELECTED REGENERATION ASSEMBLY PASSED
```

Here the four orders in the assembly output are tree orders k=14,15,16,17, corresponding to even host orders n=28,30,32,34. The manuscript supplies the odd-host-order reduction, covering n=29,31,33,35.

All 18 outer stage markers in the downloaded logs archive are present, including all 11 fresh-family phases, the older selected audit, and final assembly. All four damaged receipt controls were rejected. The historical receipt check and intermediate finalizer use archived metadata and explicitly describe their checkpointed structure. That wording is retained in the unedited log, not hidden. It is the later regeneration phases and new assembly gate, rather than an earlier receipt-only PASS, that establish successful execution of the specified full procedure. Fresh conditioned computation starts at zero and completes the exact 44,176-group / 225,953-premise domain. The assembly copies newly regenerated result families and uses archived domains/reference data as specified in the frozen scripts. This is *staged selected regeneration*, not a claim to have rerun discarded exploratory searches or to have independently proved the mathematical reductions.

## Focused recheck of n = 28

- [Refined Actions run 50407622575](https://github.com/bmr3/Erdos580Public/actions/runs/50407622575): **success**, source `b02b62216c7174bbffc86b6cc68453f0e37871f6`.
- [Original artifact 17275697600](https://github.com/bmr3/Erdos580Public/actions/runs/50407622575/artifacts/17275697600), SHA-256 `1aa2fd56465edf61e88832d9cebd3767cba6dd81ead00963cd483f7fbe03b622`.
- Permanent [original ZIP](order28-strict-actions-artifact.zip), [complete log](order28-strict-actions.log), [original process exit code 0](order28-strict-actions.exit). Artifact digest and all nine internal manifest entries checked.
- 3,159 distinct tree classes; 1,016 screening residual pairs; 239 certificates, 11,699 nodes, and 519,281 graph clauses.
- Entire independently assigned 12,192-branch inventory covered: 6,249 circumference arithmetic; 2,017 fresh profile-engine branches; 1,150 core paths in cycles; 28 fresh short templates; 2,745 independently checked core-certificate branches; 3 fresh chord constraints.
- Actual terminal gate: `ORDER 28 FRESH COMPUTATIONAL COVERAGE PASSED 12192`.

The focused checker independently implements the inventory, certificate checking, actual witness search and branch coverage; it also uses the frozen package's profile/template/chord engines. It is not a fully independent implementation of every engine and is not a Lean formalization. Both successful runs are author-provided reproduction evidence. External verification of Target35 remains for the reviewer; the mathematical reductions, external theorems and engine soundness are not established merely by green Actions status.

## Independently reproduce

From a fresh checkout of the audit branch:
```bash
bash review35/run-review.sh 28 "$HOME/target35-order28-review"
bash review35/run-review.sh full "$HOME/target35-complete-review"
```

Read [the review guide](README.md) and [proof-to-code review notes](MATHEMATICAL_REVIEW.md). The frozen `target35/REVIEWER.md` remains untouched, including its historical statement that full replay was pending; this document supersedes that status only. No changes to the mathematical package or the theorem statement.
