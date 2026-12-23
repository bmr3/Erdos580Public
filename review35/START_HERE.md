# Start here — Erdős #580, Target35 independent reproduction

**Scope:** finite extension of the vertex formulation of Erdős #580 from the prior bound n ≤ 27 to n ≤ 35 (new host orders 28–35). This package records successful **computational replay**, not an external verdict or a Lean formalization of the new orders.

## Completed independent profile audit — 22 December 2026 (Cancún)

**All 506,202 selected unconditioned profile identities and all 225,953 selected conditioned premises have now been independently positively regenerated.** The original complete 1,211,478-identity full reproduction remains successful. The [latest audit](closure22/next/FINAL_INDEPENDENT_AUDIT.md) includes the [successful distributed Actions run](https://github.com/bmr3/Erdos580Public/actions/runs/51209842866), actual downloaded artifact, independent recheck, all 19 special partitions / 130 premises, 153 explicit refutation trees / 1,113,661 proof nodes, and the replacement G3 lemma. See the precise trust boundary in that audit. This is not an external VERIFIED ruling.

## Mathematical audit of the reductions — 22 December 2026

The [new lemma-by-lemma audit](math22/README.md) checks the written mathematical implications against primary sources and relevant code, including equality, low-parent leaf reservations, block coverage, deletion, packing and the unrestricted-B G3 replacement. Two newly written, independent checkers ran successfully: the complete inductive inventory through tree order 17 (497,380 leaf attachments) and exact screening/elementary branch audit (82,572 residual pairs; all 674,548 elementary exclusions valid). Both exit codes are 0. The audit gives commands, raw logs, and explicit remaining trust boundaries.

## 1. Paper and source

- [Manuscript (PDF)](../target35/Target35_public.pdf) · [LaTeX](../target35/Target35_public.tex)
- [Frozen reviewer guide](../target35/REVIEWER.md) · [Stage-by-stage guide](../target35/REPRODUCE_FRESH.md) · [Proof-to-code audit](../target35/Target35_closure_audit_16Dec.md)
- [Review supplement and scope](README.md) · [Mathematical review notes](MATHEMATICAL_REVIEW.md) · **[Engine-to-lemma contracts](ENGINE_CONTRACTS.md)** · [Supplemental independent profile reference (22 December)](semantic_recheck/README.md)
- Original mathematical package: `0f1078ed21dfeedd18785dd97500c6de8c196d77`.
- Reproduction supplement and permanent evidence: `bf87be2a6b89f3466a36c1a6dbfc5123476e927e`. The complete `target35/` directory is unchanged from the original mathematical package.

The historical status in the frozen reviewer guide is superseded by the successful run below. Its files have deliberately not been edited.

## 2. Independent fresh reproduction

Use Ubuntu 24.04 or an equivalent Linux setup with Bash, Git, Python 3.12 with venv (`python3` must resolve to 3.12), GCC/G++ (C++20, UBSan runtime), GNU coreutils, findutils, tar, unzip and flock. NetworkX 3.6.1 is included and installed with a pinned hash.

**Required for full mode: native Z3 shared library (`libz3`).** The historical certificate audit imports `29/target41/core_sat.py`, which calls `ctypes.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')` at import time. Even though the selected old certificate checks do not use Z3's exploratory UNSAT decisions as certificates, the shared library and C API must be loadable. The `z3` executable alone, or a Python package not visible to the dynamic linker, is insufficient. On Ubuntu 24.04, typical prerequisites are:

```bash
sudo apt-get update
sudo apt-get install -y git python3.12 python3.12-venv gcc g++ libubsan1 libz3-4 coreutils findutils tar unzip util-linux
```

Before starting the full run, test the **same library lookup and C symbols** used by the older-target audit:

```bash
python3 - <<'PY'
import ctypes as C
import ctypes.util
import sys
assert sys.version_info[:2] == (3, 12), "Use Python 3.12"
name = ctypes.util.find_library("z3") or "libz3.so.4"
lib = C.CDLL(name)
for symbol in ("Z3_mk_config", "Z3_mk_context", "Z3_del_config",
               "Z3_del_context", "Z3_eval_smtlib2_string"):
    getattr(lib, symbol)
print("PASS: native Z3 C API available:", name)
PY
```

If this fails, install the distribution's native Z3 runtime (on Ubuntu, `libz3-4`; `libz3-dev` can also provide linker metadata). A separately installed Z3 library can be used if the dynamic linker resolves it under the lookup above; make it visible to the linker and repeat the preflight before running the full replay. No particular Python Z3 binding is required. The replay currently uses the library's C API; the solver version is not pinned by this package.

Allow at least 20 GiB of available disk space. Use a new directory for each replay. The repository is public, so no GitHub credentials or private archives are required.

```bash
git clone --branch audit/target35-full-0f1078e --single-branch \
  https://github.com/bmr3/Erdos580Public.git target35-review
cd target35-review
supplement_sha=$(git rev-parse HEAD)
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

### C. Independent conditioned-profile reference and mathematical closure supplement

**All 225,953 selected conditioned premises (44,176 groups) have now been freshly accepted by independent profile references**, with the exact union checked. The 22 changed-mode controls correctly remain unexcluded when only mode 1 is used. The references share the audited geometry table. The [22 December closure supplement](closure22/README.md) also supplies an unrestricted-B G3 exclusion lemma, verified for all 129 selected subobligations, and the now complete independent audit of the unconditioned profiles. It replaces the earlier G3 independence inference; the original full replay remains unchanged.

After the full run, return to the supplement revision containing the reference checker (the full replay above remains pinned to the original evidence revision). A receipt-only extraction also supplies the inputs for this optional check; in that case pass its work directory instead of `"$full_dir/work"`:

```bash
git checkout --detach "$supplement_sha"
git diff --exit-code 0f1078ed21dfeedd18785dd97500c6de8c196d77 HEAD -- target35/
bash review35/closure22/reproduce.sh conditioned "$full_dir/work" "$HOME/t35-reference-$(date +%s)"
```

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

**Review boundary:** the full procedure regenerates the selected computational obligations from a new work directory using archived job domains, witness inputs, and comparison data. It does not rerun discarded exploratory searches and does not by itself certify the prose reductions or every engine's soundness. The [latest closure supplement](closure22/README.md) provides substantial new independent evidence, including the replacement G3 lemma and every conditioned premise. The remaining semantic checks remain open to external review. No external VERIFIED status is claimed.
