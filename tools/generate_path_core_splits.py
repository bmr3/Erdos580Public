"""Produce explicit split-core placements, not a search over host graphs.
Removing a nonparent internal path vertex yields two paths. Put the longer
one in K8 and the shorter in K5; Lean checks the complete partial embedding.
"""
import networkx as nx
from pathlib import Path
import json

known=json.loads('{"((((((((((())))())()))))))":[45],"((((((((((()))())())))))))":[45],"((((((((((())())()))))))))":[45],"((((((((((()())())))))))))":[43,44,45],"((((((((((())))()))())))))":[38,39,41,42,43,44,45],"((((((((((())()))())))))))":[38,39,41,42,43,44,45],"((((((((((())())))()))))))":[45],"((((((((((()))())))())))))":[45],"((((((((((()())))())))))))":[43,44,45],"((((((((((())()))))())))))":[38,39,41,42,43,44,45],"((((((((((()())))))())))))":[43,44,45],"((((((((((())())))))()))))":[45],"((((((((((())()))))))())))":[38,39,41,42,43,44,45],"((((((((((()())))))))())))":[43,44,45]}')
def key(g):
    def root(v,p):
        return "("+"".join(sorted(root(w,v) for w in g[v] if w!=p))+")"
    return min(root(v,None) for v in g)
def fs(xs): return "{"+",".join(map(str,sorted(xs)))+"}"
def arr(xs): return "#["+",".join(map(str,xs))+"]"
def es(g): return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted(e)) for e in g.edges()))+"]"

lines=["import Erdos580.PathCoreApplication","namespace Erdos580.GeneratedPathCore",
       "open Erdos580 Erdos580.GraphConnection Erdos580.Screening",
       "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
seen=set()
final=["import GeneratedBlock3.PathCoreSplits","import Erdos580.PathExtremalFinish","namespace Erdos580.GeneratedPathCore","open Erdos580 Erdos580.GraphConnection Erdos580.Screening"]
for j,g in enumerate(nx.nonisomorphic_trees(13)):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    name=key(g)
    if name not in known: continue
    seen.add(name)
    F=g.subgraph([u for u in g if g.degree(u)>1])
    assert len(F)==9 and nx.is_tree(F) and max(dict(F.degree()).values())==2
    v=next(u for u in F if F.degree(u)==2 and g.degree(u)==2)
    A=set(F)-{v}
    comps=sorted(nx.connected_components(F.subgraph(A)),key=len,reverse=True)
    assert len(comps)==2 and len(comps[0])<=8 and len(comps[1])<=5
    a,b=[next(u for u in comp if u in F[v]) for comp in comps]
    f={u:i for i,u in enumerate(sorted(comps[0]))}
    f.update({u:8+i for i,u in enumerate(sorted(comps[1]))})
    path=list(nx.shortest_path(F,*[u for u in F if F.degree(u)==1]))
    assert len(path)==9
    pm={u:i for i,u in enumerate(path)}
    t=f"target{j}"
    r=f"row{j}"
    lines += [f"def {t} : Edges := {es(g)}",
              f"theorem residual{j} : residual 0 13 {t} = {known[name]} := by native_decide",
              f"def {r} : SplitCoreRow := ⟨{fs(A)},{v},{a},{b},{arr(f.get(u,0) for u in range(13))}⟩",
              f"theorem checked{j} : SplitCoreOK {t} {r} := by native_decide",
              f"theorem equality_case{j} (G : SimpleGraph (Fin 26))",
              "    (L : Finset (Fin 26)) (e : Fin 13 ≃ (L : Set (Fin 26)))",
              "    (hS : Lᶜ.card = 13)",
              "    (hdeg : ∀ x ∈ L, 13 ≤ (neighbors G x).card)",
              "    (hclique : ∀ u w : Fin 13, u ≠ w →",
              "      (u.val < 8 ↔ w.val < 8) → G.Adj (e u).val (e w).val)",
              "    (hcross : ∀ u w : Fin 13, u.val < 8 → 8 ≤ w.val →",
              "      ¬ G.Adj (e u).val (e w).val) :",
              f"    Contains G (pattern 13 {t}) := by",
              f"  exact splitCoreOK_sound {t} {r} checked{j} G L e hS hdeg hclique hcross",
              f"#print axioms equality_case{j}",
              f"def fullMap{j} (u : Fin 13) : Fin 9 := ({arr(pm.get(u,0) for u in range(13))} : Array (Fin 9))[u.val]?.getD 0",
              f"theorem fullChecked{j} : FullPathCoreOK {t} {r} fullMap{j} := by native_decide",
              f"theorem threshold{j} : ∀ m ∈ residual 0 13 {t}, 38 ≤ m := by native_decide",
              f"theorem either_case{j} (G : SimpleGraph (Fin 26)) (hL : (high G 13).card = 13)",
              "    (hc : Dense13Alternative (G.induce (high G 13 : Set (Fin 26)))) :",
              f"    Contains G (pattern 13 {t}) :=",
              f"  path_core_of_dichotomy {t} {r} fullMap{j} checked{j} fullChecked{j} G hL hc",
              f"#print axioms either_case{j}"]
    final += [f"theorem excluded{j} (G : SimpleGraph (Fin 26)) (hL : (high G 13).card = 13)",
              f"    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) ∈ residual 0 13 {t}) :",
              f"    Contains G (pattern 13 {t}) := by",
              f"  exact either_case{j} G hL (dense13_path9_or_split_cliques _ ((Fintype.card_coe (high G 13)).trans hL) (threshold{j} _ hm))",
              f"#print axioms excluded{j}"]
assert seen==set(known) and len(seen)==14
assert sum(map(len,known.values()))==46
out=Path("GeneratedBlock3")
out.mkdir(exist_ok=True)
(out/"PathCoreSplits.lean").write_text("\n".join(lines+["end Erdos580.GeneratedPathCore"])+"\n")
(out/"PathCoreExclusions.lean").write_text("\n".join(final+["end Erdos580.GeneratedPathCore"])+"\n")
print("14 path-core placements, 46 residual pairs; both alternatives and unconditional application generated.")
