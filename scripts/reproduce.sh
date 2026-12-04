#!/usr/bin/env bash
# Public reproduction of original successful run #203. Linux/GNU tools required.
# This adapter has not been rerun in the public repository. No git push or Actions.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
command -v elan >/dev/null || { echo 'Install elan first: https://lean-lang.org/install/'; exit 2; }
command -v timeout >/dev/null || { echo 'GNU coreutils timeout is required'; exit 2; }
if [ -e lean/.lake/build ] || [ -e lean/Generated ]; then echo 'Use a fresh checkout for a clean replay'; exit 2; fi
python3 -m venv .reproduction-venv
source .reproduction-venv/bin/activate
cd lean
elan toolchain install "$(cat lean-toolchain)"

# Fetch dependencies
printf '\n%s\n' "Fetch dependencies"
lake update

# Fetch Mathlib cache
printf '\n%s\n' "Fetch Mathlib cache"
lake exe cache get

# Verify exact public source snapshot
printf '\n%s\n' "Verify exact public source snapshot"
set -euo pipefail
while IFS=$'\t' read -r sha path; do
  actual=$(git -C .. hash-object -- "$path")
  test "$actual" = "$sha" || { echo "Mismatch: $path"; exit 1; }
done < ../audit/source-blobs.tsv
python3 - <<'PY'
import json
from pathlib import Path
old=json.loads(Path("../audit/run-203/dependency-revisions.json").read_text())
current={p["name"]:p["rev"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"]}
assert current==old,(current,old)
PY

# Record pinned inputs and install the generator dependency once
printf '\n%s\n' "Record pinned inputs and install the generator dependency once"
set -euo pipefail
mkdir -p reports
git -C .. rev-parse HEAD | tee reports/source-commit.txt
git -C .lake/packages/mathlib rev-parse HEAD | tee reports/mathlib-commit.txt
test "$(cat reports/mathlib-commit.txt)" = 8f9d9cff6bd728b17a24e163c9402775d9e6a365
git -C .lake/packages/Erdos548 rev-parse HEAD | tee reports/erdos548-commit.txt
test "$(cat reports/erdos548-commit.txt)" = 4d1fc53e731c1bf68538543c47634ee761459ee9
cp lake-manifest.json reports/
lean --version | tee reports/lean-version.txt
python3 -m pip install networkx==3.6.1
python3 -c 'import networkx; assert networkx.__version__ == "3.6.1"'
df -h .

# Rebuild pinned Erdos548 dependency omitted from project cache
printf '\n%s\n' "Rebuild pinned Erdos548 dependency omitted from project cache"
set -euo pipefail
mkdir -p reports
lake build Erdos548.Resolutions.Erdos548_192usd_21h 2>&1 | tee reports/erdos548-dependency.log
test -s .lake/packages/Erdos548/.lake/build/lib/lean/Erdos548/Resolutions/Erdos548_192usd_21h.olean
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/erdos548-dependency.log; then exit 1; fi

# Compile formalization
printf '\n%s\n' "Compile formalization"
set -euo pipefail
mkdir -p reports
lake build 2>&1 | tee reports/build.log
if grep -Eq 'sorryAx|declaration uses .sorry.' reports/build.log; then exit 1; fi

# Audit base and extremal proofs
printf '\n%s\n' "Audit base and extremal proofs"
set -euo pipefail
mkdir -p reports
lake env lean Audit.lean 2>&1 | tee reports/base-audit.log
lake env lean Erdos580/Extremal548.lean 2>&1 | tee reports/extremal-audit.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/base-audit.log reports/extremal-audit.log; then exit 1; fi

# Assemble verified tree coverage
printf '\n%s\n' "Assemble verified tree coverage"
set -euo pipefail
python3 ../tools/generate_tree_witnesses.py
mkdir -p reports .lake/build/lib/lean/GeneratedTrees
for n in $(seq 1 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedTrees/Level$n.olean GeneratedTrees/Level$n.lean
done
for n in $(seq 1 12); do
  lake env lean -o .lake/build/lib/lean/GeneratedTrees/Closure$n.olean GeneratedTrees/Closure$n.lean 2>&1 | tee reports/tree-closure-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/tree-closure-$n.log; then exit 1; fi
done
lake env lean -o .lake/build/lib/lean/GeneratedTrees/All.olean GeneratedTrees/All.lean 2>&1 | tee reports/tree-cover.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/tree-cover.log; then exit 1; fi

# Check equality layouts through order 13
printf '\n%s\n' "Check equality layouts through order 13"
set -euo pipefail
python3 ../tools/generate_equality_layouts.py
mkdir -p reports .lake/build/lib/lean/GeneratedEquality
for n in $(seq 2 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedEquality/Order$n.olean GeneratedEquality/Order$n.lean 2>&1 | tee reports/equality-layout-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/equality-layout-$n.log; then exit 1; fi
done

# Prove equality and complete-component structure for every tree through order 13
printf '\n%s\n' "Prove equality and complete-component structure for every tree through order 13"
set -euo pipefail
python3 ../tools/assemble_equality.py
lake env lean -o .lake/build/lib/lean/GeneratedEquality/All.olean GeneratedEquality/All.lean 2>&1 | tee reports/equality-through13.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/equality-through13.log; then exit 1; fi
grep -F 'equality_through13' reports/equality-through13.log
grep -F 'clique_partition_through13' reports/equality-through13.log

# Verify concrete Lemma 3.3 rooted layouts
printf '\n%s\n' "Verify concrete Lemma 3.3 rooted layouts"
set -euo pipefail
python3 ../tools/generate_exceptional_witnesses.py
mkdir -p reports .lake/build/lib/lean/GeneratedExceptional
for n in $(seq 2 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedExceptional/Order$n.olean GeneratedExceptional/Order$n.lean 2>&1 | tee reports/exceptional-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/exceptional-$n.log; then exit 1; fi
done

# Verify concrete Lemma 3.2 rooted layouts
printf '\n%s\n' "Verify concrete Lemma 3.2 rooted layouts"
set -euo pipefail
python3 ../tools/generate_one_leaf_witnesses.py
mkdir -p reports .lake/build/lib/lean/GeneratedOneLeaf
for n in $(seq 2 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedOneLeaf/Order$n.olean GeneratedOneLeaf/Order$n.lean 2>&1 | tee reports/one-leaf-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/one-leaf-$n.log; then exit 1; fi
done

# Apply assembled equality to normalized screening
printf '\n%s\n' "Apply assembled equality to normalized screening"
set -euo pipefail
lake env lean -o .lake/build/lib/lean/AssembledScreening.olean AssembledScreening.lean 2>&1 | tee reports/assembled-screening.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/assembled-screening.log; then exit 1; fi
grep -F 'normalized_candidate_through13' reports/assembled-screening.log

# Verify full screening and core layouts without shape exclusions
printf '\n%s\n' "Verify full screening and core layouts without shape exclusions"
set -euo pipefail
python3 ../tools/generate_full_screening.py
mkdir -p reports .lake/build/lib/lean/GeneratedFullScreen
for n in $(seq 2 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedFullScreen/Order$n.olean GeneratedFullScreen/Order$n.lean 2>&1 | tee reports/full-screen-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/full-screen-$n.log; then exit 1; fi
done

# Verify concrete relative degree-test witnesses
printf '\n%s\n' "Verify concrete relative degree-test witnesses"
set -euo pipefail
python3 ../tools/generate_relative_witnesses.py
mkdir -p reports .lake/build/lib/lean/GeneratedRelative
for n in $(seq 2 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedRelative/Order$n.olean GeneratedRelative/Order$n.lean 2>&1 | tee reports/relative-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/relative-$n.log; then exit 1; fi
done

# Assemble exhaustive semantic classification
printf '\n%s\n' "Assemble exhaustive semantic classification"
set -euo pipefail
python3 ../tools/assemble_screening.py
mkdir -p reports .lake/build/lib/lean/GeneratedJoined
lake env lean -o .lake/build/lib/lean/JoinedScreening.olean JoinedScreening.lean 2>&1 | tee reports/joined-screening.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/joined-screening.log; then exit 1; fi
for n in $(seq 2 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedJoined/Order$n.olean GeneratedJoined/Order$n.lean 2>&1 | tee reports/joined-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/joined-$n.log; then exit 1; fi
done
lake env lean -o .lake/build/lib/lean/GeneratedJoined/All.olean GeneratedJoined/All.lean 2>&1 | tee reports/joined-all.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/joined-all.log; then exit 1; fi
grep -F 'normalized_residual_through13' reports/joined-all.log

# Close Block 2 on the original residual pairs
printf '\n%s\n' "Close Block 2 on the original residual pairs"
set -euo pipefail
mkdir -p reports .lake/build/lib/lean/GeneratedPathLike .lake/build/lib/lean/GeneratedBlock2
lake build Erdos580.LongPathFinish 2>&1 | tee reports/long-path.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/long-path.log; then exit 1; fi
python3 ../tools/generate_pathlike_witnesses.py
python3 ../tools/assemble_block2.py
lake env lean -o .lake/build/lib/lean/FinalScreening.olean FinalScreening.lean 2>&1 | tee reports/final-screening.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/final-screening.log; then exit 1; fi
for n in $(seq 2 13); do
  lake env lean -o .lake/build/lib/lean/GeneratedPathLike/Order$n.olean GeneratedPathLike/Order$n.lean 2>&1 | tee reports/pathlike-$n.log
  lake env lean -o .lake/build/lib/lean/GeneratedBlock2/Order$n.olean GeneratedBlock2/Order$n.lean 2>&1 | tee reports/block2-$n.log
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/pathlike-$n.log reports/block2-$n.log; then exit 1; fi
done
lake env lean -o .lake/build/lib/lean/GeneratedBlock2/All.olean GeneratedBlock2/All.lean 2>&1 | tee reports/block2-all.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/block2-all.log; then exit 1; fi
grep -F 'normalized_original_residual_through13' reports/block2-all.log

# Reconstruct and fingerprint all archived refutations
printf '\n%s\n' "Reconstruct and fingerprint all archived refutations"
python3 regenerate_bundle.py
python3 emit_packed.py
python3 emit_graph_witness.py
python3 emit_core_theorems.py

# Compile all 84 regenerated certificates exactly once
printf '\n%s\n' "Compile all 84 regenerated certificates exactly once"
set -euo pipefail
mkdir -p reports .lake/build/lib/lean/Generated
good=0
for i in $(seq 1 14); do
  for c in $(seq 8 13); do
    name="Case_${i}_${c}"
    limit=300
    if [ "$name" = Case_14_8 ]; then limit=2400; fi
    log="reports/$name.log"
    if ! timeout "$limit" lake env lean -o ".lake/build/lib/lean/Generated/$name.olean" "Generated/$name.lean" > "$log" 2>&1; then
      cat "$log"
      exit 1
    fi
    for declaration in no_solution no_graph no_labeled_graph no_unlabeled_graph; do
      grep -Fq "$name.$declaration" "$log"
    done
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$log"; then cat "$log"; exit 1; fi
    good=$((good+1))
    echo "PASS $name ($good/84)"
  done
done
test "$good" -eq 84
echo "Accepted $good / 84" | tee reports/summary.txt

# Combine all longest-cycle exclusions into 14 core theorems
printf '\n%s\n' "Combine all longest-cycle exclusions into 14 core theorems"
set -euo pipefail
lake env lean -o .lake/build/lib/lean/Generated/CoreTheorems.olean Generated/CoreTheorems.lean 2>&1 | tee reports/core-theorems.log
for i in $(seq 1 14); do grep -F "core_${i}_of_long_cycle" reports/core-theorems.log; done
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/core-theorems.log; then exit 1; fi

# Check all analytic Block 3 modules
printf '\n%s\n' "Check all analytic Block 3 modules"
set -euo pipefail
mkdir -p reports
lake build Erdos580.CoreCircumference Erdos580.CircumferenceEquality Erdos580.PathCoreApplication Erdos580.PathExtremalFinish Erdos580.LastTwelveCycles Erdos580.LastSpider Erdos580.TwoShortArms 2>&1 | tee reports/analytic.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' reports/analytic.log; then exit 1; fi

# Generate and compile exact exclusion modules
printf '\n%s\n' "Generate and compile exact exclusion modules"
set -euo pipefail
mkdir -p reports .lake/build/lib/lean/GeneratedBlock3
for script in generate_archived_core_maps generate_path_core_splits generate_short_arm_cycles generate_exceptional_exclusions generate_last12 generate_lower_branch_three generate_two_short generate_last_spider; do
  python3 "../tools/$script.py"
done
for module in ArchivedMaps ArchivedApplications ArchivedStrictExclusions ArchivedEqualityExclusions PathCoreSplits PathCoreExclusions ShortArms11 ShortArms12 ShortArms13 ExceptionalExclusions LastTwelve LowerBranchThree13 TwoShort12 TwoShort13 LastSpiderExclusions; do
  lake env lean -o ".lake/build/lib/lean/GeneratedBlock3/$module.olean" "GeneratedBlock3/$module.lean" 2>&1 | tee "reports/$module.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "reports/$module.log"; then exit 1; fi
done

# Prove exact coverage and every original residual exclusion
printf '\n%s\n' "Prove exact coverage and every original residual exclusion"
set -euo pipefail
python3 ../tools/assemble_block3.py
for module in Assembly11 Assembly12 Assembly13 AssemblyAll; do
  lake env lean -o ".lake/build/lib/lean/GeneratedBlock3/$module.olean" "GeneratedBlock3/$module.lean" 2>&1 | tee "reports/$module.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "reports/$module.log"; then exit 1; fi
done
grep -F 'block3_all_original_pairs_excluded' reports/AssemblyAll.log

# Audit literal theorem and whitelist the transitive axioms
printf '\n%s\n' "Audit literal theorem and whitelist the transitive axioms"
set -euo pipefail
cat > PublicationAudit.lean <<'LEAN'
import GeneratedBlock3.AssemblyAll
import Erdos580.Extremal548

#print Erdos580.Statement
#print Erdos580.Target27
#print Erdos580.high
#print Erdos580.neighbors
#print Erdos580.Contains

-- Independently state the finite problem using explicit adjacency
-- filters and Mathlib's own non-induced containment predicate.
noncomputable def LiteralVertex580Through27 : Prop := by
  classical
  exact ∀ n : Nat, 1 ≤ n → n ≤ 27 →
    ∀ G : SimpleGraph (Fin n),
      (n+1)/2 ≤ (Finset.univ.filter (fun v : Fin n =>
        (n+1)/2 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card)).card →
      ∀ t : Nat, 1 ≤ t → t ≤ n/2 →
        ∀ T : SimpleGraph (Fin t), T.IsTree → T.IsContained G

theorem literal_vertex580_through27 : LiteralVertex580Through27 := by
  classical
  intro n hn h27 G hG t ht htn T hT
  apply (Erdos580.contains_iff_isContained T G).mp
  apply Erdos580.target27 n hn h27 G _ t ht htn T hT
  simpa only [Erdos580.high, Erdos580.neighbors] using hG

#check Erdos580.target27
#print axioms Erdos548.tree_free_edge_bound
#print axioms Erdos580.target27
#print axioms literal_vertex580_through27
LEAN
lake env lean PublicationAudit.lean 2>&1 | tee reports/publication-audit.log
python3 - <<'PY'
import re
from pathlib import Path
text = Path("reports/publication-audit.log").read_text()
classical = {"propext", "Classical.choice", "Quot.sound"}
allowed = classical | {"Lean.ofReduceBool", "Lean.trustCompiler"}
for name, whitelist in [
    ("Erdos548.tree_free_edge_bound", classical),
    ("Erdos580.target27", allowed),
    ("literal_vertex580_through27", allowed),
]:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", text, re.S)
    if not match:
        raise SystemExit(f"Missing axiom audit for {name}")
    actual = {x.strip() for x in match.group(1).split(",") if x.strip()}
    if not actual <= whitelist:
        raise SystemExit(f"Unexpected axioms for {name}: {actual - whitelist}")
    print(f"PASS {name}: {sorted(actual)}")
if "sorryAx" in text:
    raise SystemExit("sorryAx detected")
PY
cp PublicationAudit.lean reports/
find Generated* -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum > reports/generated-sources.sha256
sha256sum ../certificates26.json.gz > reports/certificate-file.sha256
echo 'PASS: clean project reconstruction and literal Target27 axiom audit' | tee reports/publication-result.txt
