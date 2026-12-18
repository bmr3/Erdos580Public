# Start here — Erdős #580, Target35 independent reproduction

**Scope:** finite extension of the vertex formulation of Erdős #580 from host orders 27 through 35. This package records successful **computational replay**, not an external verdict or a Lean formalization of the new orders.

## 1. Paper and source

- [Manuscript (PDF)](../target35/Target35_public.pdf) · [LaTeX](../target35/Target35_public.tex)
- [Frozen reviewer guide](../target35/REVIEWER.md) · [Stage-by-stage guide](../target35/REPRODUCE_FRESH.md) · [Proof-to-code audit](../target35/Target35_closure_audit_16Dec.md)
- [Review supplement and scope](README.md) · [Mathematical review notes](MATHEMATICAL_REVIEW.md)
- Original mathematical package: `0f1078ed21dfeedd18785dd97500c6de8c196d77`.
- Reproduction supplement and permanent evidence: `bf87be2a6b89f3466a36c1a6dbfc5123476e927e`. The complete `target35/` directory is unchanged from the original mathematical package.

The historical status in the frozen reviewer guide is superseded by the successful run below. Its files have deliberately not been edited.

## 2. Independent fresh reproduction

Use Ubuntu 24.04 or an equivalent Linux setup with Bash, Git, Python 3.12 with venv, GCC/G++ (C++20, UBSan runtime), the Z3 shared library, coreutils, findutils, tar, unzip and flock. NetworkX 3.6.1 is included and installed with a pinned hash. On Ubuntu 24.04, typical prerequisites are:

```bash
sudo apt-get update
sudo apt-get install -y git python3.12 python3.12-venv gcc g++ libubsan1 libz3-4 coreutils findutils tar unzip util-linux
```

Allow at least 20 GiB of available disk space. Use a new directory for each replay. The repository is public, so no GitHub credentials or private archives are required.

```bash
git clone --branch audit/target35-full-0f1078e --single-branch \
  https://github.com/bmr3/Erdos580Public.git target35-review
cd target35-review
git checkout --detach bf87be2a6b89f3466a36c1a6dbfc5123476e927e
git diff --exit-code 0f1078ed21dfeedd18785dd97500c6de8c196d77 HEAD -- target35/
```

### A. Complete reproduction of the new range (required)

```bash
full_dir="$HOME/target35-full-$(date +%s)"
bash review35/run-review.sh full "$full_dir"
```

Expect exit code zero, with the following final gates in `"$full_dir/full.log"`:

```text
PASS all 1211478 branch identities; selected fresh premises 225953 missing 0
NEW SELECTED REGENERATION ASSEMBLY PASSED
```

The wrapper runs the original frozen `target35/review.sh full` from a fresh work directory. It also records the precise source revision, environment, log, process and tee exit codes, stage-log archive, and SHA-256 manifest. Do not treat a receipt-only PASS or the historical checkpoint output as the full-run result.

### B. Supplementary check of n = 28

```bash
order28_dir="$HOME/target35-order28-$(date +%s)"
bash review35/run-review.sh 28 "$order28_dir"
```

Expect exit code zero and:

```text
ORDER 28 FRESH COMPUTATIONAL COVERAGE PASSED 12192
```

Verify each newly produced evidence directory (after its respective run):

```bash
(cd "$full_dir" && sha256sum -c SHA256SUMS && cat exit-code.txt)
(cd "$order28_dir" && sha256sum -c SHA256SUMS && cat exit-code.txt)
```

The focused check supplies independent inventory, certificate/witness and coverage checkers, together with fresh runs of the package's profile/template/chord engines. It does not independently reimplement every engine.

For the exact original standalone full-mode command, see [the frozen reviewer guide](../target35/REVIEWER.md); it can be run directly from a separate clean checkout at the mathematical package revision. For reconstruction of the separate Target27 dependency, see the [previous Lean package](https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6).

## 3. Recorded computational evidence

| Check | Clean Actions run | Permanent original evidence |
|---|---|---|
| Full selected regeneration | [Success / 50404660300](https://github.com/bmr3/Erdos580Public/actions/runs/50404660300) | [ZIP](full-actions-artifact.zip) · [log](full-actions.log) · [exit code](full-actions.exit) |
| Focused n=28 recheck | [Success / 50407622575](https://github.com/bmr3/Erdos580Public/actions/runs/50407622575) | [ZIP](order28-strict-actions-artifact.zip) · [log](order28-strict-actions.log) · [exit code](order28-strict-actions.exit) |

Both downloaded ZIPs are stored byte-for-byte and include the nested stage-log archives. The ZIP digests and internal SHA-256 manifests have been checked. To verify the saved ZIPs from a checkout, use:

```bash
(cd review35 && sha256sum -c ACTIONS_ARTIFACTS.sha256)
```

The full run took approximately 37 minutes on its runner; runtime on other machines may differ. [Detailed result and scope](FULL_REPLAY_RESULT.md) · [Short reviewer-facing summary](REVIEWER_SUMMARY.md).

**Review boundary:** the full procedure regenerates the selected computational obligations from a new work directory using archived job domains, witness inputs, and comparison data. It does not rerun discarded exploratory searches and does not by itself certify the prose reductions or every engine's soundness. These remain open to external review. No external VERIFIED status is claimed.
