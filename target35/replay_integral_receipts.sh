#!/usr/bin/env bash
# Replay the checkers on the accepted historical and staged receipts.
# This does NOT regenerate all search outputs from an empty checkpoint.
set -euo pipefail
case "$#" in 2) ;; *) echo "Usage: $0 ARCHIVE_DIRECTORY NEW_WORK_DIRECTORY" >&2; exit 64;; esac
A=$(cd "$1" && pwd)
W=$(realpath -m "$2")
[[ ! -e "$W" ]] || { echo "Work directory already exists: $W" >&2; exit 64; }
Z=Target35_integrated_replay_audit_15Dec.zip
E=Target35_integral_evidence_16Dec.tar.gz
M=Target35_integral_evidence_SHA256SUMS.txt
HERE=$(cd "$(dirname "$0")" && pwd)
(cd "$A"; sha256sum -c "$HERE/archives.sha256")
mkdir -p "$W/frozen"
unzip -q "$A/$Z" -d "$W/frozen"
(cd "$W/frozen"; sha256sum --quiet -c SHA256SUMS; sha256sum --quiet -c INPUT_SHA256SUMS)
F="$W/final_clean_16Dec"; B="$F/base"; P="$F/profiles"
mkdir -p "$B" "$P" "$F/hypergraphs" "$F/continuation" "$F/backup"
unzip -q "$W/frozen/inputs/Target35_publication_audit_14Dec_updated.zip" -d "$B"
unzip -q "$W/frozen/inputs/Target35_final_profiles_semantic_audit_15Dec.zip" -d "$P"
unzip -q "$W/frozen/inputs/Target35_hypergraph_semantic_replay_15Dec.zip" -d "$F/hypergraphs"
unzip -q "$W/frozen/inputs/Target35_profile_continuation_audit.zip" -d "$F/continuation"
for d in "$B" "$P" "$F/hypergraphs" "$F/continuation"; do (cd "$d"; sha256sum --quiet -c SHA256SUMS); done
(cd "$B/inputs"; sha256sum --quiet -c ../audit/INPUT_SHA256SUMS)
for item in '29:Erdos580_Target29_closure.zip' '31:Erdos580_Target31_closure.zip' '33:Erdos580_Target33_closure_Target35_checkpoint.zip' '35:Erdos580_Target35_closure.zip'; do
  d=${item%%:*}; a=${item#*:}; mkdir -p "$B/$d"; unzip -q "$B/inputs/$a" -d "$B/$d"
done
# Frozen originals for exact selection identity comparisons.
cp "$B/audit/k16/branches.jsonl" "$F/backup/k16_branches.original.jsonl"
cp "$B/audit/k16/tasks.jsonl" "$F/backup/k16_tasks.original.jsonl"
# The supplement glob must see the accepted replays only. Keep historical
# attempts in a separate directory without changing any archived bytes.
mkdir -p "$F/backup/stability_old"
find "$B/audit/k17_stability" -maxdepth 1 -type f -name "*replay*.jsonl" -exec mv -t "$F/backup/stability_old" -- {} +
tar -xzf "$A/$E" -C "$W"
(cd "$W"; sha256sum --quiet -c "$HERE/$M")
cd "$W"
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0
bash final_clean_16Dec/finalize_integral.sh
cat final_clean_16Dec/logs/final_identity_gate.log
