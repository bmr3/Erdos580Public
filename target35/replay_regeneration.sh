#!/usr/bin/env bash
# Reuse the frozen search engines, without importing their accepted output checkpoints.
# Run on a scratch tree produced by replay_integral_receipts.sh. Old evidence is untouched.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0
[[ $# -ge 2 && $# -le 3 ]] || { echo "Usage: $0 RECEIPT_WORK {prepare|profiles|exact|hypergraphs|dependencies|conditioned|conditioned-archived-deps} [PROFILE_NAME]" >&2; exit 64; }
W=$(cd "$1" && pwd); F="$W/final_clean_16Dec"; B="$F/base"; R="$W/regeneration_17Dec"; P="$R/profile_work"; E="$R/exact_work"; H="$R/hypergraphs"; D="$W/frozen"
[[ -f "$F/logs/final_identity_gate.exit" && $(cat "$F/logs/final_identity_gate.exit") == 0 ]]
[[ $(python -c 'import networkx;print(networkx.__version__)') == 3.6.1 ]]
mkdir -p "$P/logs/profile_fresh" "$E/logs" "$E/work15" "$H"
# Copy inputs and code only. Source links are recreated explicitly; never link a result ledger.
cp "$F/profile_work/"{plan.tsv,replay_profile_records.py,run_profiles.sh} "$P/"
cp -r "$F/profile_work/accepted_jobs" "$P/"
cp "$F/exact_work/run_exact.sh" "$E/"
cp "$F/exact_work/work15/"*.{py,cpp} "$E/work15/"
cp "$F/continuation/"geom{16,17}_cpp.h "$E/"
cp "$F/continuation/"profile_fresh_status_{16,17}.csv "$E/"
cp "$F/exact_work/profile_fresh_status_17.original.csv" "$E/"
for x in 29 31 33 35 phase4 phase5 phase6 phase8; do
  ln -sfn "$B/$x" "$P/$x"
done
for x in 33 35; do ln -sfn "$B/$x" "$E/$x"; done
# Restore the exact pre-continuation selection of cases.
python - "$E" "$F/exact_work" <<'PYSEL'
# The 17-exact and 17-fast domains were disjointly assigned in the original run.
# Only read the keys of the frozen job lists, never their positive-result fields.
import csv,json,pathlib,sys
e,ref=map(pathlib.Path,sys.argv[1:])
def keys(name):
    k=set()
    for i,c,ms,_ in map(json.loads,(ref/'work15'/f'{name}_jobs.jsonl').open()):
        for m in ms:
            z=i,c,m;assert z not in k;k.add(z)
    return k
a,b=keys('exact17'),keys('exactfast17')
assert not a&b
def key(r):return tuple(int(r[x]) for x in ('index','c','m'))
with (e/'profile_fresh_status_17.original.csv').open() as f:
    rd=csv.DictReader(f); rows=list(rd);fields=rd.fieldnames
assert {key(r) for r in rows if r['status']=='historical_only'}==a|b
with (e/'profile_fresh_status_17.csv').open('w') as f:
    wr=csv.DictWriter(f,fieldnames=fields);wr.writeheader()
    wr.writerows(r for r in rows if r['status']!='historical_only' or key(r) in a)
PYSEL
flags=(-O3 -shared -fPIC -fsanitize=undefined -fno-sanitize-recover=undefined)
export TARGET35_ARCHIVE_DIR="$B/inputs"
case "$2" in
 prepare) echo "Prepared source links and inputs in $R";;
 profiles)
   if [[ $# == 3 ]]; then
     IFS=$'\t' read -r k input src fn name < <(awk -F '\t' -v n="$3" '$5==n' "$P/plan.tsv")
     [[ "$name" == "$3" ]]
     (cd "$P"; python -u replay_profile_records.py "$k" "$input" "$src" "$fn" 3)
     printf '0\n' > "$P/logs/$name.exit"
   else
     bash "$P/run_profiles.sh"
   fi;;
 exact)
   bash "$E/run_exact.sh"
   python - "$E" "$F/exact_work" <<'PY'
import json,sys,pathlib
def claims(p):
    s=set()
    for i,c,ms,yes in map(json.loads,p.open()):
        assert ms==yes and len(ms)==len(set(ms))
        for m in ms:
            z=i,c,m;assert z not in s;s.add(z)
    return s
for n in ('exact16','exact17','exactfast17'):
    p=pathlib.Path('work15')/(n+'_jobs.jsonl')
    a=claims(pathlib.Path(sys.argv[1])/p); b=claims(pathlib.Path(sys.argv[2])/p)
    assert a==b,(n,len(a-b),len(b-a))
    print('PASS exact regenerated identities',n,len(a))
PY
   ;;
 hypergraphs)
   bash "$F/hypergraphs/replay_hypergraph_stage.sh" "$B" "$H"
   python - "$H" "$F/hypergraph_fresh" <<'PYH'
import pathlib,sys,json
def claims(path):
    return {(i,c,m,tuple(map(tuple,e)),mode) for i,c,m,kind,n,num,old,reps,ds,st in map(json.loads,(path/'fresh_old_dependencies.jsonl').open()) for e,mode in ds}
a,b=map(lambda s:claims(pathlib.Path(s)),sys.argv[1:])
assert a==b
print('PASS exact regenerated hypergraph premises',len(a))
PYH
   # This receipt refers only to the new structural replay.
   printf '0\n' > "$R/hypergraphs.exit";;
 dependencies)
   # New structural selections from the historical witness/candidate inputs.
   Q="$R/dependency_audit"; mkdir -p "$Q"
   bash "$B/audit/build.sh" "$B/35/target35"
   mkdir -p "$B/35/audit"
   cp "$B/audit/resolved_round4_provenance.csv" "$B/35/audit/"
   cp "$B/audit/"{conditional_dependencies.py,color_dependencies.py,core_witness.so,cycle_witness.so} "$Q/"
   python -u "$Q/conditional_dependencies.py" "$B/35/target35"
   python -u "$Q/color_dependencies.py" "$B/35/target35"
   python - "$Q" "$B/audit" <<'PYDEP'
import pathlib,json,sys
a,b=map(pathlib.Path,sys.argv[1:])
for n in ('conditional_branch_dependencies.jsonl','color_branch_dependencies.jsonl'):
    def read(p):
        rows=list(map(json.loads,p.open()));d={tuple(r[:3]):r for r in rows}
        assert len(rows)==len(d);return d
    assert read(a/n)==read(b/n),n
    print('PASS exact regenerated dependency records',n,len(read(a/n)))
PYDEP
   printf '0\n' > "$R/dependencies.exit";;
 conditioned|conditioned-archived-deps)
   if [[ "$2" == conditioned ]]; then
     [[ -f "$R/hypergraphs.exit" && $(cat "$R/hypergraphs.exit") == 0 ]] || { echo 'Run hypergraphs first' >&2; exit 2; }
     [[ -f "$R/dependencies.exit" && $(cat "$R/dependencies.exit") == 0 ]] || { echo 'Run dependencies first' >&2; exit 2; }
     deps="$H"; output="$R/conditioned.jsonl"
   else
     deps="$F/hypergraph_fresh"; output="$R/conditioned_archived_deps.jsonl"
   fi
   bash "$B/audit/build.sh" "$B/35/target35"
   gcc "${flags[@]}" -I"$B/audit" "$D/two_dp_cache_checked.c" -o "$R/two_dp_cache_checked.so"
   export TARGET35_CACHE_LIB="$R/two_dp_cache_checked.so"
   python -u "$D/replay_selected_final.py" "$B" "$deps" "$output"
   python "$D/replay_selected_final.py" "$B" "$deps" "$output" --check
   # Exact claims must be identical to the final integral ledger.
   python - "$output" "$F/fresh_selected.jsonl" <<'PY'
import json,sys
def read(p):
    r={}
    for i,c,e,mode,ms,yes in map(json.loads,open(p)):
        k=i,c,tuple(map(tuple,e)),mode
        assert k not in r and ms==yes and len(ms)==len(set(ms))
        r[k]=set(ms)
    return r
a,b=map(read,sys.argv[1:]);assert a==b
print('PASS exact regenerated conditioned domain',len(a),sum(map(len,a.values())))
PY
   ;;
 *) exit 64;;
esac
