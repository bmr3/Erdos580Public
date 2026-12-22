#!/usr/bin/env bash
# Fresh independent profile and G3 audit. Not a replacement for target35/review.sh full.
set -euo pipefail
unset PYTHONOPTIMIZE
R=$(cd "$(dirname "$0")" && pwd)
[[ $# == 3 ]] || { echo "usage: $0 conditioned|unconditioned|all WORK NEW_OUTPUT_DIRECTORY" >&2; exit 64; }
mode=$1
[[ "$mode" == conditioned || "$mode" == unconditioned || "$mode" == all ]] || exit 64
WORK=$(realpath "$2")
OUT=$(realpath -m "$3")
[[ ! -e "$OUT" ]] || { echo 'Use an unused output directory' >&2; exit 64; }
mkdir -p "$OUT"
F="$WORK/receipts/final_clean_16Dec"
B="$F/base"
J="$F/fresh_selected.jsonl"
[[ -f "$J" && -f "$B/audit/geom17_cpp.h" ]]
flags=(-O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined)
workers=${WORKERS:-6}
python3 "$R/check_g3_unrestricted.py" "$B/audit/resolved_full.csv" | tee "$OUT/g3.log"
if [[ "$mode" != unconditioned ]]; then
    bash "$R/../semantic_recheck/reproduce.sh" "$WORK" "$OUT/semantic"
    g++ "${flags[@]}" -I "$B/audit" "$R/reference_batch.cpp" -o "$OUT/reference_batch"
    python3 "$R/check_batch_controls.py" "$B" "$J" "$OUT/semantic/negative-control.jsonl" "$OUT/reference_batch" | tee "$OUT/batch-negative.log"
    python3 "$R/batch_reference.py" "$B" "$J" "$OUT/reference_batch" "$OUT/conditioned-one" --workers "$workers" --chunk 250 | tee "$OUT/conditioned-one.log"
    python3 "$R/verify_full_conditioned.py" "$J" "$OUT/conditioned-one" "$OUT/semantic/reference-two.jsonl" | tee "$OUT/conditioned-union.log"
fi
if [[ "$mode" != conditioned ]]; then
    for k in 14 15 16 17; do
        g++ "${flags[@]}" -DORDER=$k -I "$B/phase5" "$R/reference_unconditional.cpp" -o "$OUT/reference-k$k"
    done
    python3 "$R/recheck_unconditioned.py" "$F" "$OUT" "$OUT/unconditioned-one" --workers "$workers" --chunk 250 | tee "$OUT/unconditioned-one.log"
    if [[ -s "$OUT/unconditioned-one/open.jsonl" ]]; then
        python3 "$R/recheck_unconditioned.py" "$F" "$OUT" "$OUT/unconditioned-two" --workers "$workers" --chunk 32 --from-open "$OUT/unconditioned-one/open.jsonl" | tee "$OUT/unconditioned-two.log"
        python3 "$R/verify_unconditioned.py" "$F" "$OUT/unconditioned-one" "$OUT/unconditioned-two" --require-complete | tee "$OUT/unconditioned-union.log"
    else
        python3 "$R/verify_unconditioned.py" "$F" "$OUT/unconditioned-one" --require-complete | tee "$OUT/unconditioned-union.log"
    fi
fi
