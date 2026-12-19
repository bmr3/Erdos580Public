#!/usr/bin/env bash
# Invoked from lean/ by the Case_14_8 continuation workflow.
set -euo pipefail
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
ns=Case_14_8
mode=${1:?mode}
out=.lake/build/lib/lean/GeneratedPartition
mkdir -p kernel-reports partition-progress "$out" .lake/build/lib/lean/{Target35Kernel,Generated}
compile_block() {
  local i=$1 n="Block$1" log="kernel-reports/Block$1.log"
  if timeout 600 lake env lean --tstack=262144 -o "$out/$n.olean" "GeneratedPartition/$n.lean" 2>&1 | tee "$log" &&
      python3 ../tools/target27_partition_audit_generic.py "$ns" "GeneratedPartition/$n.lean" "$log"; then
    if sha256sum "GeneratedPartition/$n.lean" > "partition-progress/$n.sha256" && sha256sum "$out/$n.olean" > "partition-progress/$n.olean.sha256"; then return 0; fi
  fi
  rm -f "$out/$n.olean"
  return 1
}

case "$mode" in
deps)
  sha256sum -c generated.sha256
  lake update
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 8f9d9cff6bd728b17a24e163c9402775d9e6a365
  test "$(git -C .lake/packages/Erdos548 rev-parse HEAD)" = 4d1fc53e731c1bf68538543c47634ee761459ee9
  lake exe cache get
  lean --version
  lake build Erdos580.CycleRelabel 2>&1 | tee kernel-reports/prerequisites.log
  for m in FragmentedRefutation LocalRefutation WitnessBlocks; do
    lake env lean -o ".lake/build/lib/lean/Target35Kernel/$m.olean" "Target35Kernel/$m.lean" 2>&1 | tee "kernel-reports/$m.log"
  done
  ;;
prepare)
  python3 ../tools/target27_partition_large.py --case "$ns" --threshold 384
  python3 ../tools/target27_split_remaining.py "$ns"
  python3 ../tools/target27_resume_case148.py prepare --membership ../previous --first ../checked1 --second ../checked2
  # Explicitly check the original failing block before enabling the expensive matrix.
  compile_block 605
  echo 605 >> partition-progress/accepted.txt
  sort -nu partition-progress/accepted.txt -o partition-progress/accepted.txt
  test "$(wc -l < partition-progress/accepted.txt)" -eq 1363
  echo 'PASS REPAIRED BLOCK 605'
  ;;
shard)
  shard=${2:?shard}
  export_dir=shard-export
  mkdir -p "$export_dir"/{checked,failed}
  touch "$export_dir/accepted.txt" "$export_dir/failures.txt"
  python3 - "$shard" > "$export_dir/assigned.txt" <<'PY'
from pathlib import Path
import sys
a=set(map(int,Path("partition-progress/accepted.txt").read_text().split()))
assert len(a)==1363 and 605 in a
pending=sorted(set(range(2619))-a)
shard=int(sys.argv[1])
assert 0<=shard<8
print("\n".join(map(str,pending[shard::8])))
PY
  deadline=$((SECONDS+17400))
  while read -r i; do
    if [ "$SECONDS" -ge "$deadline" ]; then
      printf '%s deadline\n' "$i" >> "$export_dir/failures.txt"
      break
    fi
    n="Block$i"
    if compile_block "$i"; then
      cp "$out/$n.olean" "kernel-reports/$n.log" "partition-progress/$n.sha256" "partition-progress/$n.olean.sha256" "$export_dir/checked/"
      echo "$i" >> "$export_dir/accepted.txt"
    else
      cp "kernel-reports/$n.log" "$export_dir/failed/"
      echo "$i compilation-or-audit" >> "$export_dir/failures.txt"
    fi
  done < "$export_dir/assigned.txt"
  printf 'SHARD %s accepted %s / %s\n' "$shard" "$(wc -l < "$export_dir/accepted.txt")" "$(wc -l < "$export_dir/assigned.txt")"
  test ! -s "$export_dir/failures.txt"
  cmp "$export_dir/assigned.txt" "$export_dir/accepted.txt"
  ;;
root)
  python3 ../tools/target27_resume_case148.py merge --shards ../shards
  timeout 14400 lake env lean --tstack=262144 -o "$out/Root.olean" GeneratedPartition/Root.lean 2>&1 | tee kernel-reports/Root.log
  python3 ../tools/target27_partition_audit_generic.py "$ns" GeneratedPartition/Root.lean kernel-reports/Root.log
  echo "PASS NUMERICAL ROOT $ns" | tee partition-progress/root-pass.txt
  ;;
final)
  test "$(cat partition-progress/root-pass.txt)" = "PASS NUMERICAL ROOT $ns"
  python3 ../tools/target27_partition_audit_generic.py "$ns" GeneratedPartition/Root.lean kernel-reports/Root.log
  mkdir -p .lake/build/lib/lean/GeneratedWitnessFinal witness-logs
  python3 ../tools/target27_witness_generic.py "$ns"
  compile_witness() {
    local m=$1
    timeout 600 lake env lean --tstack=262144 -o ".lake/build/lib/lean/$m.olean" "$m.lean" 2>&1 | tee "witness-logs/${m//\//_}.log"
  }
  compile_witness GeneratedWitnessFinal/Base
  count=$(cat GeneratedWitnessFinal/count.txt)
  for ((i=0;i<count;i++)); do
    compile_witness "GeneratedWitnessFinal/Part$i"
    python3 ../tools/target35_axiom_audit.py "witness-logs/GeneratedWitnessFinal_Part$i.log" "$ns.witness_part$i"
  done
  compile_witness GeneratedWitnessFinal/All
  python3 ../tools/target35_axiom_audit.py witness-logs/GeneratedWitnessFinal_All.log "$ns.witness_checked"
  sed 's/GeneratedWitness7/GeneratedWitnessFinal/g' ../tools/target27_finalize_witness7.py > /tmp/finalize_case148.py
  python3 /tmp/finalize_case148.py
  timeout 3600 lake env lean --tstack=262144 -o ".lake/build/lib/lean/Generated/$ns.olean" GeneratedPartition/Final.lean 2>&1 | tee kernel-reports/Final.log
  cat kernel-reports/Data.log kernel-reports/Root.log kernel-reports/Final.log > kernel-reports/complete-case.log
  python3 ../tools/target27_kernel_audit.py "$ns" kernel-reports/complete-case.log
  ;;
*) exit 64;;
esac
