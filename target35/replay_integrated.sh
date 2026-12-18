#!/usr/bin/env bash
# A single entry point for the executed audit stages. This does not certify the theorem.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
O=$(realpath -m "${1:?new output directory}")
MODE=${2:-audit}
bash "$D/replay_integrated_core.sh" "$O" "$MODE"
bash "$D/replay_earlier_stage.sh" "$O"
bash "$D/replay_last_two_clean.sh" "$O"
printf 'SELECTED INTEGRATED AUDIT PASSED; NOT A COMPLETE TARGET35 PROOF REPLAY.\n' | tee "$O/INTEGRATED_STATUS.txt"
