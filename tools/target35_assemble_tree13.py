"""Assemble literal source coverage into the original exhaustive theorem.
All indices are checked by Lean, including the size of the source inventory."""
from pathlib import Path
p=Path("GeneratedLocalTrees13")
size=551
chunk=8
groups=(size+chunk-1)//chunk
assert {q.stem for q in p.glob("Source*.lean")}=={f"Source{i}" for i in range(size)}
pre="namespace Erdos580.GeneratedTrees\nopen Erdos580 Erdos580.Target35Kernel\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
for j in range(groups):
    a=j*chunk
    b=min(a+chunk,size)
    lines=[f"import GeneratedLocalTrees13.Source{i}" for i in range(a,b)]
    lines += [pre,
       f"theorem source12Group{j} (i : Fin level12.size) (hl : {a} ≤ i.val) (hu : i.val < {b}) : SourceCoverage 12 level12 level13 i := by",
       "  have hcases : "+" ∨ ".join(f"i.val = {k}" for k in range(a,b))+" := by omega",
       "  rcases hcases with "+" | ".join(f"h{k}" for k in range(a,b))]
    for k in range(a,b):
        lines += [f"  · have he : i = source12_{k}Index := Fin.ext h{k}",
                  f"    rw [he]",f"    exact source12_{k}_covered"]
    lines += [f"#print axioms source12Group{j}","end Erdos580.GeneratedTrees"]
    (p/f"Group{j}.lean").write_text("\n".join(lines)+"\n")
lines=[f"import GeneratedLocalTrees13.Group{j}" for j in range(groups)]
lines += [pre,"theorem closure12_local : ∀ Q ∈ levelGraphs 12 level12, ∀ p : Fin 12,",
          "    ∃ R ∈ levelGraphs 13 level13, Nonempty (attachLeaf Q p ≃g R) := by",
          "  apply source_coverage_complete 12 level12 level13",
          "  intro i",
          "  have hs : level12.size = 551 := by decide +kernel",
          "  have hi : i.val < 551 := lt_of_lt_of_eq i.isLt hs",
          "  have hcases : "+" ∨ ".join(f"({j*chunk} ≤ i.val ∧ i.val < {min((j+1)*chunk,size)})" for j in range(groups))+" := by omega",
          "  rcases hcases with "+" | ".join(f"h{j}" for j in range(groups))]
for j in range(groups):
    lines.append(f"  · exact source12Group{j} i h{j}.1 h{j}.2")
lines += ["#print axioms closure12_local","end Erdos580.GeneratedTrees"]
(p/"Assembly.lean").write_text("\n".join(lines)+"\n")

# Preserve all older names and proofs; the new source/group modules have a
# distinct module path and distinct declaration names.
allpath=Path("GeneratedTrees/All.lean")
s=allpath.read_text()
def once(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a))
    s=s.replace(a,b)
once("import GeneratedLocalTrees.Assembly","import GeneratedLocalTrees.Assembly\nimport GeneratedLocalTrees13.Assembly")
once("  | 12 => levelGraphs 12 level12","  | 12 => levelGraphs 12 level12\n  | 13 => levelGraphs 13 level13")
once("theorem reps_eq12 : representatives 12 = levelGraphs 12 level12 := rfl","theorem reps_eq12 : representatives 12 = levelGraphs 12 level12 := rfl\ntheorem reps_eq13 : representatives 13 = levelGraphs 13 level13 := rfl")
once("complete_through12 : ∀ n, 0<n → n≤12","complete_through13 : ∀ n, 0<n → n≤13")
once("treeCover_of_leaf_closure representatives 12","treeCover_of_leaf_closure representatives 13")
once("n = 11 := by omega","n = 11 ∨ n = 12 := by omega")
pattern=" | ".join(["rfl"]*11)
once("rcases hcases with "+pattern+"\n","rcases hcases with "+pattern+" | rfl\n")
once("      exact closure11_local\n","      exact closure11_local\n    · rw [reps_eq12, reps_eq13]\n      exact closure12_local\n")
once("#print axioms complete_through12","#print axioms complete_through13")
allpath.write_text(s)
print(f"Generated {groups} source groups and order-13 universal assembly")
