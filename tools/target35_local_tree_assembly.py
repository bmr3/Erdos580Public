"""Assemble literal source coverage into the original exhaustive theorem.
All indices are checked by Lean, including the size of the source inventory."""
from pathlib import Path
p=Path("GeneratedLocalTrees")
size=235
chunk=16
groups=(size+chunk-1)//chunk
assert {q.stem for q in p.glob("Source*.lean")}=={f"Source{i}" for i in range(size)}
pre="namespace Erdos580.GeneratedTrees\nopen Erdos580 Erdos580.Target35Kernel\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
for j in range(groups):
    a=j*chunk
    b=min(a+chunk,size)
    lines=[f"import GeneratedLocalTrees.Source{i}" for i in range(a,b)]
    lines += [pre,
       f"theorem sourceGroup{j} (i : Fin level11.size) (hl : {a} ≤ i.val) (hu : i.val < {b}) : SourceCoverage 11 level11 level12 i := by",
       "  have hcases : "+" ∨ ".join(f"i.val = {k}" for k in range(a,b))+" := by omega",
       "  rcases hcases with "+" | ".join(f"h{k}" for k in range(a,b))]
    for k in range(a,b):
        lines += [f"  · have he : i = source11_{k}Index := Fin.ext h{k}",
                  f"    rw [he]",f"    exact source11_{k}_covered"]
    lines += [f"#print axioms sourceGroup{j}","end Erdos580.GeneratedTrees"]
    (p/f"Group{j}.lean").write_text("\n".join(lines)+"\n")
lines=[f"import GeneratedLocalTrees.Group{j}" for j in range(groups)]
lines += [pre,"theorem closure11_local : ∀ Q ∈ levelGraphs 11 level11, ∀ p : Fin 11,",
          "    ∃ R ∈ levelGraphs 12 level12, Nonempty (attachLeaf Q p ≃g R) := by",
          "  apply source_coverage_complete 11 level11 level12",
          "  intro i",
          "  have hs : level11.size = 235 := by decide +kernel",
          "  have hi : i.val < 235 := lt_of_lt_of_eq i.isLt hs",
          "  have hcases : "+" ∨ ".join(f"({j*chunk} ≤ i.val ∧ i.val < {min((j+1)*chunk,size)})" for j in range(groups))+" := by omega",
          "  rcases hcases with "+" | ".join(f"h{j}" for j in range(groups))]
for j in range(groups):
    lines.append(f"  · exact sourceGroup{j} i h{j}.1 h{j}.2")
lines += ["#print axioms closure11_local","end Erdos580.GeneratedTrees"]
(p/"Assembly.lean").write_text("\n".join(lines)+"\n")
allpath=Path("GeneratedTrees/All.lean")
s=allpath.read_text()
assert s.count("import GeneratedTrees.Closure11")==1
assert s.count("exact levelClosure_sound 11 level11 level12 rows11 closure11")==1
s=s.replace("import GeneratedTrees.Closure11","import GeneratedLocalTrees.Assembly").replace("exact levelClosure_sound 11 level11 level12 rows11 closure11","exact closure11_local").replace("set_option maxHeartbeats 2000000","set_option maxHeartbeats 0")
allpath.write_text(s)
print(f"Generated {groups} source groups and the complete_through12 assembly")
