# Independent review of Target35

The [public manuscript](Target35_public.pdf) concerns the **vertex** formulation of Erdős #580. A graph of order n with at least ceil(n/2) vertices of degree at least ceil(n/2) should contain every nonempty tree of order at most floor(n/2). The claim under review extends the finite interval from 27 through 35. The new even host orders are 28, 30, 32 and 34. Deleting one vertex gives the corresponding odd orders by the reduction in the paper.

## From a clean checkout

Use Linux with Bash 5, Python 3.12 with venv and pip, GNU coreutils and findutils, unzip, tar, util-linux (flock), awk, grep and cmp. Full regeneration also needs GCC, G++, the c++ command and the UBSan runtime. The reference compiler was GCC 14.2.0. Use a persistent volume with several GiB free. No private repository, ChatGPT access, Python package index, or GitHub token is needed after checkout. NetworkX 3.6.1 and its license are in vendor/. The only Python dependency is installed into a separate virtual environment with its wheel hash checked.

From the repository root, record the revision and run the first check.

```bash
git rev-parse HEAD
bash target35/review.sh receipts
```

This verifies the public files and nested manifests, checks the archived stage results, reconstructs the branch assignment and exact premise union, then tests four deliberately damaged copies of the selected checkpoint. Expected output includes

```text
PASS all 1211478 branch identities; selected fresh premises 225953 missing 0
PASS receipt coverage and negative controls. Archived positive records were used.
```

To regenerate all selected positive-producing families and run the final join, use

```bash
bash target35/review.sh full
```

The full command also works without first running receipts. It runs the frozen selected audit, original and exact profiles, hypergraphs, conditional dependencies, conditioned calculations, auxiliary and template families, dense blocks, special partitions, stability and the final assembly. It uses the archived job domains, witness inputs and reference outputs for comparison. The regeneration commands write their own positive ledgers. This is a staged replay of the selected proof obligations. Discarded exploratory searches are outside its scope.

Only accept the full procedure if the command exits zero and prints
`NEW SELECTED REGENERATION ASSEMBLY PASSED`. An earlier PASS line or a timeout does not suffice. The complete full-mode sequence has not yet been validated end to end. Please report the first failing stage, exit code and corresponding log if it fails.

## Resuming and preserving evidence

The runner prints its work directory. Both modes default to the same directory under HOME keyed by the review manifest. Supply a new, nonexistent directory as the second argument to start independently, for example `bash target35/review.sh full "$HOME/target35-independent-run"`. Reuse that path to resume your own work. Completed stages are skipped on resume. Do not share a work directory across machines or use another person's completion markers. The runner retains interrupted extraction or assembly directories with an interrupted suffix. It never treats a failed command as completed. Some inner replay programs keep partial output. If a partial record was truncated, preserve the logs and restart in a new directory.

Keep the checkout SHA, environment versions, full stdout/stderr, logs/ and the final assembled/final_clean_16Dec/logs/ directory. The [stage-by-stage guide](REPRODUCE_FRESH.md) gives individual commands for investigating a failure. The dated historical README and replay_integrated.sh are archival material, not the top-level reviewer entry point.

## What to examine mathematically

| Obligation | Where to look after the receipt extraction |
|---|---|
| Tree coverage, screening and residual pairs | final_clean_16Dec/base/phase1/audit/tree_coverage.cpp and base/screening_check.py |
| Elementary circumference exclusions | frozen/check_assembly.py |
| Profile masks and exact continuation | final_clean_16Dec/profile_work/plan.tsv and exact_work/work15/ |
| Stability, template coverage and partitions | final_clean_16Dec/base/audit/k16/, k17_stability/ and special_partitions/ |
| Hypergraph premises and their C implementations | final_clean_16Dec/hypergraphs/, frozen/replay_selected_final.py and final_clean_16Dec/base/audit/ |
| Exact branch union | Target35_integral_identity_check_16Dec.py and final_clean_16Dec/finalize_integral.sh |

The frozen inputs include historical experiments. In particular, phase4/bench_anchor.py and phase4/replay_anchor.py import audit_unsigned_replay.py, which is absent from the archives. Neither script is called by the selected proof route. The C fragments product_tail.c and embed_cache_tail.c are embedded in the complete C sources and should not be compiled separately.

The extension trusts the mathematical reductions, stated external theorems, implementations, toolchain and hardware. The receipt check also relies on previously accepted computations. A coverage check alone cannot establish soundness of a combinatorial rule. See the [proof-to-code audit](Target35_closure_audit_16Dec.md), [run report](Target35_integral_certification_16Dec.md) and [review notes](AUDIT_17Dec.md).

The previous [Target27 proof](https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6) is a separate dependency. To rebuild it, follow that revision's instructions and run its scripts/reproduce.sh in a separate checkout. The Target35 command does not run Lean. The Target27 native-computation trust assumptions are stated in the paper. No external verdict for Target35 is claimed.

[Recorded receipt, selected-audit and build checks](REVIEW_TESTS.log)
