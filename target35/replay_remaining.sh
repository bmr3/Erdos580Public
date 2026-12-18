#!/usr/bin/env bash
# Recover the remaining selected witness families in a separate work tree.
# Source engines are those in the frozen archive; no new exclusions are sought.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0
[[ $# == 2 ]] || { echo "Usage: $0 RECEIPT_WORK {prepare|earlier|aux16|templates16|dense17|partitions17|stability17}" >&2; exit 64; }
W=$(cd "$1" && pwd); F="$W/final_clean_16Dec"; S="$W/regeneration_17Dec/remaining"; O="$S/final_clean_16Dec"; B="$O/base"; Q="$B/audit"; L="$S/stage_receipts"
HERE=$(cd "$(dirname "$0")" && pwd)
[[ -f "$F/logs/final_identity_gate.exit" && $(cat "$F/logs/final_identity_gate.exit") == 0 ]]
[[ $(python -c 'import networkx;print(networkx.__version__)') == 3.6.1 ]]
if [[ "$2" == prepare ]]; then
  [[ ! -e "$S" ]] || { echo 'Already exists: do not overwrite a working replay' >&2; exit 64; }
  mkdir -p "$O/logs" "$O/backup" "$L"
  cp -a "$F/base" "$O/"
  cp "$F/run_family.sh" "$O/"
  mkdir -p "$B/35/audit"
  cp "$B/audit/resolved_round4_provenance.csv" "$B/35/audit/"
  cp "$W/Target35_aux15_bound_audit(1).py" "$S/"
  # Remove accepted outputs for these selected families; leave frozen
  # candidate lists, witness inputs, and reference domains intact.
  rm -f "$B/publication/"{short14_replay,chord14_replay,aux15_replay,extra_profile_replay}.jsonl
  rm -f "$Q/k16/"{replay,clique_replay,general_replay,exact_general_replay}.jsonl
  rm -f "$Q/dense_replay.jsonl" "$Q/special_partitions/partition_replay.jsonl"
  rm -f "$Q/k17_stability/"*replay*.jsonl "$Q/k17_stability/"last3_*_templates.jsonl
  rm -rf "$B/logs/stability"
  mkdir -p "$B/logs/stability"
  printf '0\n' > "$L/prepare.exit"
  echo "Prepared $O"
  exit
fi
[[ -f "$L/prepare.exit" && $(cat "$L/prepare.exit") == 0 ]]
export TARGET35_ARCHIVE_DIR="$B/inputs"
stage() {
 local n=$1;shift
 if [[ -f "$L/$n.exit" && $(cat "$L/$n.exit") == 0 ]]; then echo "Already complete: $n"; return; fi
 echo "RUN $n"
 "$@" >"$L/$n.log" 2>&1
 printf '0\n' > "$L/$n.exit"
 echo "PASS $n"
}
run() { bash "$O/run_family.sh" "$1"; }
case "$2" in
 earlier)
   stage earlier run earlier
   ;;
 aux16)
   stage aux16 run k16aux
   # Exact union checked together with templates16 below.
   ;;
 templates16)
   [[ -f "$L/aux16.exit" ]]
   stage clique16 python -u "$Q/k16/replay_clique.py" "$B/33/target33"
   stage general16 python -u "$HERE/replay_general16_selected.py" "$B" "$F/base/audit/k16/general_replay.jsonl" "$Q/k16/general_replay.jsonl"
   stage exact16 run k16exact
   stage gate16 python "$Q/k16/verify_aux.py" "$B/33/target33"
   ;;
 dense17)
   stage build17 run k17build
   stage dense17 run k17dense
   stage dense17_gate bash -c 'cd "$1"; python audit/verify_consolidated.py' _ "$B"
   ;;
 partitions17)
   stage partitions17 run k17parts
   # This checker covers earlier records as well as the 140 extra profiles.
   stage early_record_checks python "$W/frozen/check_auxiliary_records.py" "$B"
   ;;
 stability17)
   [[ -f "$L/partitions17.exit" ]] || { echo 'Run partitions17 first' >&2; exit 2; }
   stage stability_build bash "$B/build_stability_checked.sh"
   # GNU timeout 0 disables the timeout; the batch script itself can return
   # zero with incomplete batches, so the subsequent exact gate is mandatory.
   stage stability_historical bash -o pipefail -c 'set -e; python -u "$1/replay_stability_fresh.py" 0; python "$1/verify_fresh.py" | tee "$2"; grep -q "HISTORICAL STABILITY FRESH 1545 / 1545 full batches 30 /30" "$2"' _ "$B" "$L/stability_historical_full.log"
   stage new_build bash "$Q/k17_stability/build.sh"
   mapfile -t batches < <(python - "$F/base/audit/k17_stability/exact_general_replay.jsonl" <<'PY'
import json,sys
print('\n'.join(f'{c}:{m}' for c,m in sorted({tuple(r[:2]) for r in map(json.loads,open(sys.argv[1]))})))
PY
)
   export WORKERS=4
   stability40() {
     python -u "$Q/k17_stability/replay_refined.py" "$B/35/target35" "${batches[@]}"
     python - "$Q/k17_stability/exact_general_replay.jsonl" "$F/base/audit/k17_stability/exact_general_replay.jsonl" <<'PY40'
import json,sys
def read(p):
    keys=set()
    for c,m,ids,*_ in map(json.loads,open(p)):
        for i in ids:
            z=i,c,m;assert z not in keys;keys.add(z)
    return keys
a,b=map(read,sys.argv[1:]);assert a==b and len(a)==40
print('PASS exact 40 stability identities')
PY40
   }
   stage stability40 stability40
   stage stability_last_12_74 python -u "$Q/k17_stability/replay_last3.py" "$B/35/target35" 12:74
   stage stability_last_11_65 python -u "$Q/k17_stability/replay_last3.py" "$B/35/target35" 11:65
   stage stability_templates_gate python "$Q/k17_stability/verify_last3_records.py" "$B/35/target35"
   stage stability_partition_gate python "$Q/verify_new_supplement.py"
   ;;
 *) exit 64;;
esac
