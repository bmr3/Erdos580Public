#!/usr/bin/env bash
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
A=$(cd "${1:?usage: replay_selected_audit.sh ARCHIVES NEW_WORK [AUDIT_MODE]}" && pwd)
W=$(realpath -m "${2:?specify new work directory}")
MODE=${3:-audit}
[[ ! -e "$W" ]] || { echo "Directory already exists: $W" >&2; exit 64; }
(cd "$A"; sha256sum -c "$SRC/archives.sha256")
mkdir -p "$W/frozen"
unzip -q "$A/Target35_integrated_replay_audit_15Dec.zip" -d "$W/frozen"
(cd "$W/frozen"; sha256sum --quiet -c SHA256SUMS)
bash "$W/frozen/replay_integrated.sh" "$W/run" "$MODE"
