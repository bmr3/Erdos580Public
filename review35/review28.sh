#!/usr/bin/env bash
# Focused clean computational replay of the first new even host order.
set -euo pipefail
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
export PYTHONHASHSEED=0 PYTHONNOUSERSITE=1
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
run=$(realpath -m "${1:?Specify a new work directory}")
[[ ! -e "$run" ]] || { echo "New work directory required"; exit 64; }
mkdir -p "$run"
# The receipt extraction has its own new work directory.
bash "$root/target35/review.sh" receipts "$run/input"
W="$run/input/receipts"
B="$W/final_clean_16Dec/base"
export PATH="$run/input/venv/bin:$PATH"
# Regenerate the numerical geometry table constraints consumed by the engines.
(
  cd "$B"
  python 33/target33/audit_geometry.py
  python publication/check_profile_headers.py
  python phase5/check_lower_density.py phase5/all_tree_layouts.txt
)
for family in earlier_one_14_profile_1_14 earlier_two_14_profile_2_14; do
  bash "$root/target35/replay_regeneration.sh" "$W" profiles "$family"
done
# Regenerate the alternatives in isolation; never read old positive ledgers.
R="$W/regeneration_17Dec"
cp -a "$B" "$R/alternatives"
A="$R/alternatives"
rm -f "$A/publication/"{short14_replay,chord14_replay}.jsonl
flags=(-O3 -shared -fPIC -fsanitize=undefined -fno-sanitize-recover=undefined)
gcc "${flags[@]}" "$A/29/target29_next/embed.c" -o "$A/29/target29_next/embed2.so"
python -u "$A/publication/replay_short14_selected.py"
gcc "${flags[@]}" "$A/publication/two_checked14.c" -o "$A/publication/two_checked14.so"
python -u "$A/publication/replay_chord14.py"
g++ -O3 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all "$here/witness28.cpp" -o "$run/witness28"
python -u "$here/check28.py" "$B" "$run/witness28" "$R"
