#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
HERE=$(cd "$(dirname "$0")" && pwd)
[[ $# == 2 ]] || { echo "usage: $0 REVIEW_WORK NEW_OUTPUT_DIRECTORY" >&2; exit 64; }
WORK=$(realpath "$1")
OUT=$(realpath -m "$2")
[[ ! -e "$OUT" ]] || { echo 'Use an unused output directory' >&2; exit 64; }
mkdir -p "$OUT"
B="$WORK/receipts/final_clean_16Dec/base"
J="$WORK/receipts/final_clean_16Dec/fresh_selected.jsonl"
[[ -f "$B/audit/geom17_cpp.h" && -f "$J" ]]
printf '%s  %s\n' bddcaa29d8508ea2bad85bcd7d0c2b51ac9abbae22f329d6d3d9b4533a566a10 "$B/audit/geom17_cpp.h" 4e6dbafc50f4091be91c28162fb88fc18a10e8c079d41b08c4c0909cf0c41a2a "$J" | sha256sum -c -
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined -I "$B/audit" "$HERE/reference_profiles.cpp" -o "$OUT/reference_profiles"
run() {
 local n=$1;shift
 set +e
 python3 "$HERE/run.py" "$B" "$J" "$OUT/reference_profiles" "$OUT/$n.jsonl" "$@" | tee "$OUT/$n.log"
 local codes=("${PIPESTATUS[@]}")
 set -e
 printf '%s\n' "${codes[0]}" > "$OUT/$n.exit"
 [[ "${codes[0]}" == 0 && "${codes[1]}" == 0 ]]
}
run reference-two --all-two --workers 4 --timeout 180
run reference-one --stratified-one --workers 2 --timeout 120
run negative-control --negative-one-control --workers 2
python3 "$HERE/verify_reference_domain.py" "$J" "$OUT" | tee "$OUT/exact-reference-domain.log"
