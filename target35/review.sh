#!/usr/bin/env bash
# Independent review entry point. Run from a checkout on Linux.
set -euo pipefail
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
export PYTHONHASHSEED=0 PYTHONNOUSERSITE=1
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:-receipts}
case "$mode" in receipts|full) ;; *) echo 'Usage: bash target35/review.sh [receipts|full] [work-directory]' >&2; exit 64;; esac
[[ $# -le 2 ]]
for cmd in python3 sha256sum realpath unzip tar find awk grep cmp flock; do command -v "$cmd" >/dev/null || { echo "Missing $cmd" >&2; exit 1; }; done
if [[ "$mode" == full ]]; then
  for cmd in gcc g++ c++ timeout; do command -v "$cmd" >/dev/null || { echo "Missing $cmd" >&2; exit 1; }; done
fi
python3 -c 'import sys; assert sys.version_info[:2]==(3,12), "Use Python 3.12"'
(cd "$here"; sha256sum --quiet -c review.sha256)
id=$(sha256sum "$here/review.sha256" | cut -d' ' -f1)
run=$(realpath -m "${2:-$HOME/target35-review-${id:0:12}}")
echo "Review directory: $run"
if mkdir -p "$(dirname "$run")" && mkdir "$run" 2>/dev/null; then
  printf '%s\n' "$id" > "$run/package-id"
fi
[[ -f "$run/package-id" && $(cat "$run/package-id") == "$id" ]] || { echo 'Use a new directory or the original matching review directory.' >&2; exit 2; }
exec 9>"$run/lock"
flock -n 9 || { echo 'Another review is using this directory.' >&2; exit 2; }
mkdir -p "$run/logs"
cd "$run"
step() {
  local label=$1; shift
  if [[ -f logs/$label.ok ]]; then echo "RESUME $label"; return; fi
  echo "RUN $label"
  "$@" 2>&1 | tee "logs/$label.log"
  printf '0\n' >"logs/$label.ok"
}
# Extraction and assembly require absent targets. Retain interrupted attempts.
new_tree() {
  local label=$1 path=$2; shift 2
  if [[ ! -f logs/$label.ok && -e "$path" ]]; then mv -- "$path" "$path.interrupted.$(date +%s).$$"; fi
  step "$label" "$@"
}
if [[ ! -f logs/environment.ok ]]; then
  python3 -m venv "$run/venv"
  step environment "$run/venv/bin/python" -m pip --isolated install --disable-pip-version-check --no-index --no-deps --require-hashes --find-links "$here/vendor" -r "$here/requirements-review.txt"
fi
export PATH="$run/venv/bin:$PATH"
python -c 'import networkx,sys; assert networkx.__version__=="3.6.1" and not sys.flags.optimize; print(sys.version,networkx.__version__)'
new_tree archives archives bash "$here/prepare_archives.sh" "$run/archives"
(cd archives; sha256sum -c "$here/archives.sha256")
w="$run/receipts"
new_tree receipts "$w" bash "$here/replay_integral_receipts.sh" "$run/archives" "$w"
grep -Fx 'PASS all 1211478 branch identities; selected fresh premises 225953 missing 0' logs/receipts.log
step controls python "$here/check_negative_controls.py" "$w"
echo 'PASS receipt coverage and negative controls. Archived positive records were used.'
[[ "$mode" == full ]] || exit 0
new_tree older older bash "$here/replay_selected_audit.sh" "$run/archives" "$run/older" audit
for phase in profiles exact hypergraphs dependencies conditioned; do
  step "fresh_$phase" bash "$here/replay_regeneration.sh" "$w" "$phase"
done
new_tree remaining "$w/regeneration_17Dec/remaining" bash "$here/replay_remaining.sh" "$w" prepare
for phase in earlier aux16 templates16 dense17 partitions17 stability17; do
  step "fresh_$phase" bash "$here/replay_remaining.sh" "$w" "$phase"
done
new_tree assembled assembled bash "$here/reconcile_regenerated.sh" "$w" "$run/older" "$run/assembled"
grep -Fx 'NEW SELECTED REGENERATION ASSEMBLY PASSED' logs/assembled.log
