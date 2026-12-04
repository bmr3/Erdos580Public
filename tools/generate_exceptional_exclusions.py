"""Match the verified exceptional spider with the exact canonical labels.
Only tree isomorphism is used; Lean checks the proposed map and density lists."""
from pathlib import Path
import networkx as nx
def edges(g):
    return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted(e)) for e in g.edges()))+"]"
def is_exceptional(g):
    centers=[u for u in g if g.degree(u)==3]
    return len(centers)==1 and sorted(nx.shortest_path_length(g,centers[0],v) for v in g if g.degree(v)==1)==[4,4,4]
canonical=nx.Graph([(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(0,7),(7,8),(8,9),(3,10),(6,11),(9,12)])
rows=[]
for j,g in enumerate(nx.nonisomorphic_trees(13)):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    if not is_exceptional(g): continue
    match=nx.algorithms.isomorphism.GraphMatcher(g,canonical)
    assert match.is_isomorphic()
    rows.append((j,g,match.mapping))
assert len(rows)==1
j,g,mp=rows[0]
mapping="!["+",".join(str(mp[v]) for v in range(13))+"]"
src=f"""import Erdos580.ExceptionalSpider
import Erdos580.Screening

namespace Erdos580.GeneratedExceptional
open GraphConnection Screening

def target : Edges := {edges(g)}
def canonicalMap : Fin 13 → Fin 13 := {mapping}
theorem canonicalMap_injective : Function.Injective canonicalMap := by decide
theorem canonicalMap_edges : ∀ u v : Fin 13, (pattern 13 target).Adj u v →
    (pattern 13 spider444Edges).Adj (canonicalMap u) (canonicalMap v) := by native_decide
theorem residual_exact : residual 0 13 target = [42,43,44,45,46,47,48,49,50,51] := by native_decide
def selected : List Nat := [42,43,44,45,46,47,48,49,50,51]
theorem selected_range : ∀ (m : Nat), m ∈ selected → (42 ≤ m) ∧ (m ≤ 51) := by decide

theorem transfer (G : SimpleGraph (Fin 26)) (h : Contains G (pattern 13 spider444Edges)) :
    Contains G (pattern 13 target) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f ∘ canonicalMap,hf.comp canonicalMap_injective,?_⟩
  intro u v h
  exact he (canonicalMap_edges u v h)

theorem excluded_dense (G : SimpleGraph (Fin 26)) (hL : (high G 13).card=13)
    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) ∈ selected) :
    Contains G (pattern 13 target) := by
  have h := selected_range _ hm
  exact transfer G (exceptional_all_residual G hL h.1 h.2)

theorem excluded_if_long_cycle (G : SimpleGraph (Fin 26)) (hL : (high G 13).card=13)
    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) ≤ 51)
    (hc : ∃ (c : Nat) (hpos : 0<c) (p : Fin c → (high G 13 : Set (Fin 26))),
      8≤c ∧ CycleSequence (G.induce (high G 13 : Set (Fin 26))) hpos p) :
    Contains G (pattern 13 target) :=
  transfer G (exceptional_of_long_cycle G hL hm hc)

#print axioms residual_exact
#print axioms excluded_dense
#print axioms excluded_if_long_cycle
end Erdos580.GeneratedExceptional
"""
out=Path("GeneratedBlock3")
out.mkdir(exist_ok=True)
(out/"ExceptionalExclusions.lean").write_text(src)
print(f"Exceptional canonical tree {j}: all ten residual exclusions.")
