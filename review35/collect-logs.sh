#!/usr/bin/env bash
# Keep nested stage logs and exits under their original relative paths.
# Receipt directories may include archived logs; do not confuse those with fresh stages.
set -euo pipefail
work=$(cd "${1:?work directory}" && pwd)
dest=$(realpath -m "${2:?archive path}")
cd "$work"
find . -type f \( -name '*.log' -o -name '*.exit' -o -name '*.ok' -o -name 'stages.tsv' -o -name 'INTEGRATED_STATUS.txt' \) \
  ! -path '*/venv/*' ! -path '*/frozen/*' ! -path '*/receipts/final_clean_16Dec/*' \
  ! -path '*/assembled/final_clean_16Dec/base/*' ! -path '*/alternatives/29/*' \
  -print0 | sort -z | tar -czf "$dest" --null -T -
