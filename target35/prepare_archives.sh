#!/usr/bin/env bash
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "${1:?usage: prepare_archives.sh NEW_ARCHIVES_DIRECTORY}")
[[ ! -e "$OUT" ]] || { echo "Directory already exists: $OUT" >&2; exit 64; }
mkdir -p "$OUT"
Z=Target35_integrated_replay_audit_15Dec.zip
E=Target35_integral_evidence_16Dec.tar.gz
parts=()
for i in {00..35}; do parts+=("$SRC/archive-parts/$Z.part-$i"); done
cat -- "${parts[@]}" > "$OUT/$Z"
cp -- "$SRC/$E" "$OUT/$E"
(cd "$OUT"; sha256sum -c "$SRC/archives.sha256")
