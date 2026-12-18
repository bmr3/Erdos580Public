#!/usr/bin/env bash
# Capture a fresh run's exit code, exact source revision, environment and nested logs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
mode=${1:?Usage: run-review.sh full|28 NEW_EVIDENCE_DIRECTORY}
out=$(realpath -m "${2:?Specify a new evidence directory}")
case "$mode" in full|28) ;; *) exit 64;; esac
[[ ! -e "$out" ]] || { echo 'Specify a new evidence directory'; exit 64; }
mkdir -p "$out"
(
 cd "$root"
 git rev-parse HEAD
 git status --porcelain -- target35 review35
) > "$out/source.txt"
(cd "$root/target35"; sha256sum -c review.sha256) > "$out/input-manifest.log"
(
 date -u
 uname -a
 python3 -V
 gcc --version
 g++ --version
 df -h "$out"
) > "$out/environment.txt"
date -u > "$out/start.txt"
set +e
if [[ "$mode" == full ]]; then
  bash "$root/target35/review.sh" full "$out/work" 2>&1 | tee "$out/full.log"
else
  bash "$here/review28.sh" "$out/work" 2>&1 | tee "$out/full.log"
fi
codes=("${PIPESTATUS[@]}")
set -e
printf '%s\n' "${codes[0]}" > "$out/exit-code.txt"
printf '%s\n' "${codes[1]}" > "$out/tee-exit-code.txt"
date -u > "$out/end.txt"
bash "$here/collect-logs.sh" "$out/work" "$out/stage-logs.tar.gz"
(
 cd "$out"
 sha256sum source.txt input-manifest.log environment.txt start.txt full.log exit-code.txt tee-exit-code.txt end.txt stage-logs.tar.gz > SHA256SUMS
)
test "${codes[0]}" = 0
test "${codes[1]}" = 0
if [[ "$mode" == full ]]; then
  grep -Fx 'NEW SELECTED REGENERATION ASSEMBLY PASSED' "$out/full.log"
else
  grep -Fx 'ORDER 28 FRESH COMPUTATIONAL COVERAGE PASSED 12192' "$out/full.log"
fi
