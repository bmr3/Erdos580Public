# Independent regeneration guide (17 December 2026)

The frozen archive and accepted evidence are unchanged. The **receipt replay**
is the fast exact-identity and integrity audit. The separate commands below
recompute the selected positive-producing jobs and structural checks. Archived
job keys may specify a domain; an archived positive is not a fresh result.
Neither mode requires access to the author's ChatGPT account.

Use Linux (including an Ubuntu VM on an Apple Silicon Mac), Python 3.12,
NetworkX 3.6.1, GCC/G++ with UBSan, Bash and GNU coreutils. Use a persistent
workspace, not a service's temporary job directory. Allow several GiB of disk
and sufficient RAM for the dense host arrays. Do not use `python -O` or
`-DNDEBUG`. Keep the exact commit and compiler versions with the results.
The prior result through 27 has its own reproduction:
[bmr3/Erdos580Public at 77e1c78](https://github.com/bmr3/Erdos580Public/tree/77e1c78).

## Commands

Run from the repository root. Use a new output directory for the first two
commands. Keep the absolute path of `run` for subsequent sessions.

```bash
python3 -m venv .venv-target35
source .venv-target35/bin/activate
python -m pip install --no-index --find-links target35/vendor --require-hashes -r target35/requirements-review.txt
run="$HOME/target35-review-17Dec"
mkdir "$run"
bash target35/prepare_archives.sh "$run/archives"
bash target35/replay_integral_receipts.sh "$run/archives" "$run/receipts"
```

The next command rechecks the old selected arithmetic, tree and profile-header
audits, screening, short-cycle and template-15 jobs, rooted deletion closure,
triple certificates, extremal seven-vertex case and the final two branches.
This exercises the original frozen scripts. Their final label deliberately does
not claim a complete Target35 proof on its own.

```bash
bash target35/replay_selected_audit.sh "$run/archives" "$run/older" audit
```

The added wrappers reconstruct the directory links and exact-phase input
selections that were not present as links in the evidence tarball. Outputs are
initially absent and kept separately in `regeneration_17Dec`. Run each stage
to completion; don't interpret a timeout as acceptance. The conditioned stage
is potentially the longest and can resume from its own newly generated
checkpoint. It must not be seeded from the accepted December checkpoint.

```bash
w="$run/receipts"
bash target35/replay_regeneration.sh "$w" profiles
bash target35/replay_regeneration.sh "$w" exact
bash target35/replay_regeneration.sh "$w" hypergraphs
bash target35/replay_regeneration.sh "$w" dependencies
bash target35/replay_regeneration.sh "$w" conditioned
```

This covers 13 selected original positive profile job families, the three
exact continuations, the hypergraph/dependency replays, and all 44,176 selected
conditioned jobs. The `conditioned-archived-deps` mode is optional and is not
a substitute for the freshly regenerated dependency route above.

The remaining families use a separate scratch copy. Prepare **once**, then
run its stages (the order matters for template and stability checks):

```bash
bash target35/replay_remaining.sh "$w" prepare
bash target35/replay_remaining.sh "$w" earlier
bash target35/replay_remaining.sh "$w" aux16
bash target35/replay_remaining.sh "$w" templates16
bash target35/replay_remaining.sh "$w" dense17
bash target35/replay_remaining.sh "$w" partitions17
bash target35/replay_remaining.sh "$w" stability17
```

The 25 general-template obligations use the original motor, limited to the
assigned domain; this avoids an unneeded historical search after its assigned
outputs. Stability reruns all 30 historical batches and the 43 supplementary
identities, including the two last template batches. Check the exit codes and
exact keys, not just the textual progress. If a stage's final gate fails,
inspect the log before retrying; delete only that stage's scratch exit marker
if an earlier internal substage returned zero with incomplete output. Never
import old accepted outputs into the new regeneration paths.

After **all** commands above actually succeed, try the assembly below. It
requires new stage receipts and runs the existing global identity gate on new
ledgers. It rejects absent stages. It is not a Lean proof.

```bash
bash target35/reconcile_regenerated.sh "$w" "$run/older" "$run/assembled"
```

Expected final gate: `PASS all 1211478 branch identities; selected fresh premises 225953 missing 0`.
This reviewer convenience assembly has **not yet been executed end to end on
all newly generated outputs**. The 17 December tests are listed in
[AUDIT_17Dec.md](AUDIT_17Dec.md); the existing accepted full checkpoint was
reconciled successfully. If any fresh stage or the new assembly fails, report
it rather than inferring mathematical correctness from the archived receipts.
