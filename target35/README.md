# Target35: independent-review package

Computational extension of the **vertex formulation of Erdős problem #580 through host order 35**, using the previously verified base through order 27. This is not a proof for all orders, a new Lean formalization, or an external verdict. Start with the [reviewer-edition manuscript PDF](Target35_public.pdf), its [LaTeX source](Target35_public.tex), the [17 December review audit](AUDIT_17Dec.md), the [final run report](Target35_integral_certification_16Dec.md), and the [proof-to-code audit](Target35_closure_audit_16Dec.md). The final report supersedes the earlier audit's statements about which verification stages had run, not the mathematical obligations.

## Start here for Erdős Problem a Day

Read the [independent review guide](REVIEWER.md) for system requirements, expected output, replay scope and the mathematical checks. Run from the repository root on Linux with Python 3.12. NetworkX and its license are included. The first command audits archived results and runs negative controls. The second adds the selected regeneration stages.

```bash
bash target35/review.sh receipts
bash target35/review.sh full
```

The full route still needs an end-to-end run from empty outputs. Use a clean work directory for independent verification.

## Manual receipt check

Requires Linux, Python 3.12, NetworkX 3.6.1, Bash, unzip, tar, and GNU coreutils. The documented replay environment used Python 3.12.16 and GCC/G++ 14.2.0 with UBSan and assertions enabled. GCC/G++ and UBSan are needed for the older selected audit and for regeneration, not for checking the assembled receipts. Do not enable Python optimization or C/C++ `NDEBUG`.

From the repository root:

```sh
python3 -m venv /tmp/target35-venv
source /tmp/target35-venv/bin/activate
python -m pip install --no-index --find-links target35/vendor --require-hashes -r target35/requirements-review.txt
run=$(mktemp -d)
bash target35/prepare_archives.sh "$run/archives"
bash target35/replay_integral_receipts.sh "$run/archives" "$run/receipts"
```

The first script reconstructs the 151,037,880-byte frozen ZIP from the 36 numbered parts in this checkout and verifies its SHA-256 and the separate evidence tarball. The second checks the nested input and evidence manifests, overlays the selected fresh outputs onto the frozen inputs, and runs the finalizer in scratch. It does not fetch another copy or require a Library login. The two archives retain the original exact bytes.

The final output includes `PASS all 1211478 branch identities; selected fresh premises 225953 missing 0`. The finalizer checks exact identities and the supporting receipts rather than treating matching aggregate counts as sufficient. Do not interpret a pass as proof of soundness for the generators or as a replay of their search from scratch. Read the paper and audit to check the reductions and proof-to-code assumptions.

## Regenerating search outputs

See [REPRODUCE_FRESH.md](REPRODUCE_FRESH.md) for the full staged regeneration
instructions, separate outputs, and the fail-closed new-output assembly.
The added portable wrappers restore missing source links, split the exact
continuation domains, and reuse the original engines. The fresh hypergraph
and dependency stages and selected profile, template, and early auxiliary
families passed new tests on 17 December. The entire new-output assembly
has **not yet been run end to end**. The original 16 December files and
archives remain unchanged. For the four adversarial negative controls run
`python target35/check_negative_controls.py "$run/receipts"`.

### Historical entry points

The frozen ZIP's README and nested archives document the older selected audit and stage entry points. For the selected audit, use `bash target35/replay_selected_audit.sh "$run/archives" "$run/selected" audit`. Its optional modes are `fresh-selected`, `fresh-hypergraphs`, and `fresh-selected-and-hypergraphs`; these refer to the 15 December package, before the later set of 92 extra distinct conditioned premises. See the final report, receipts, `run_family.sh`, `profile_work/run_profiles.sh`, and `exact_work/run_exact.sh` in the evidence tarball for the later staged work. The checkpoint was reused; no uninterrupted run of all search engines from empty outputs is claimed. Use the wrappers above for the current review package.

## Public release

The files in this directory are sufficient for the receipt audit after installing the dependencies above. The [prior proof through order 27](https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6) has its own reproduction instructions. Cite the full public commit you tested. The dated manuscripts and logs are preserved for provenance. Use the public edition linked above for review.

The 16 December evidence manifest applies **inside the extracted evidence directory**. The standalone historical PDF and the archived copy have identical extracted text but different binary digests. The public manuscript has its own source and digest. The 15 December README and top-level `replay_integrated.sh` are historical files whose companion scripts are inside the frozen ZIP. Use the entry points above from a checkout.
