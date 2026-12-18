#!/usr/bin/env bash
# Assemble only after all selected regeneration routes have completed.
# Original archives and their receipt-only reconstruction are not modified.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0
[[ $# == 3 ]] || { echo "Usage: $0 RECEIPT_WORK OLDER_AUDIT_WORK NEW_ASSEMBLY_WORK" >&2; exit 64; }
W=$(cd "$1" && pwd); OLD=$(cd "$2" && pwd)/run; N=$(realpath -m "$3")
[[ ! -e "$N" ]]
F="$W/final_clean_16Dec"; R="$W/regeneration_17Dec"; S="$R/remaining"; L="$S/stage_receipts"
[[ -f "$OLD/INTEGRATED_STATUS.txt" ]] && grep -q '^SELECTED INTEGRATED AUDIT PASSED' "$OLD/INTEGRATED_STATUS.txt"
for n in earlier early_record_checks aux16 clique16 general16 exact16 gate16 build17 dense17 dense17_gate partitions17 stability_historical stability40 stability_last_12_74 stability_last_11_65 stability_templates_gate stability_partition_gate; do
  [[ -f "$L/$n.exit" && $(cat "$L/$n.exit") == 0 ]] || { echo "PENDING regeneration: $n"; exit 2; }
done
while IFS=$'\t' read -r k input src fn n; do
  [[ -f "$R/profile_work/logs/$n.exit" && $(cat "$R/profile_work/logs/$n.exit") == 0 ]] || { echo "PENDING regeneration: $n"; exit 2; }
done < "$R/profile_work/plan.tsv"
for n in exact16 exact17 exactfast17; do
  [[ -f "$R/exact_work/logs/$n.exit" && $(cat "$R/exact_work/logs/$n.exit") == 0 ]] || exit 2
done
for n in hypergraphs dependencies; do [[ -f "$R/$n.exit" && $(cat "$R/$n.exit") == 0 ]] || exit 2; done
python "$W/frozen/replay_selected_final.py" "$F/base" "$R/hypergraphs" "$R/conditioned.jsonl" --check
# Initial overlay retains archived receipt metadata as *reference*; above we
# require the new independent stage receipts before constructing the join.
mkdir -p "$N"
cp -a "$W/work" "$N/"
cp "$W/Target35_integral_identity_check_16Dec.py" "$N/"
cp -a "$F" "$N/"
A="$N/final_clean_16Dec"
rm -rf "$A/base" "$A/profile_work" "$A/exact_work" "$A/hypergraph_fresh"
cp -a "$S/final_clean_16Dec/base" "$A/"
cp -a "$R/profile_work" "$R/exact_work" "$A/"
cp -a "$R/hypergraphs" "$A/hypergraph_fresh"
cp "$R/conditioned.jsonl" "$A/fresh_selected.jsonl"
cp "$R/dependency_audit/"{conditional_branch_dependencies,color_branch_dependencies}.jsonl "$A/base/audit/"
# Older source checker reruns, in a separate clean extraction.
cp "$OLD/base/29/target41/sweep_results.json" "$A/base/29/target41/"
cp "$OLD/base/31/target31/"{audit_templates.jsonl,exact_short_results.json} "$A/base/31/target31/"
# The same audited exact-key gate must accept the new outputs.
bash "$A/finalize_integral.sh"
cat "$A/logs/final_identity_gate.log"
echo 'NEW SELECTED REGENERATION ASSEMBLY PASSED'
