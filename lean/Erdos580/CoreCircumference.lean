import Erdos580.CircumferenceWoodall
import Erdos580.ResidualCoreBridge

namespace Erdos580
open GraphConnection

private theorem cycle_edge_step {c : Nat} (u v : Fin c)
    (h : (u.val,v.val) ∈ cycleEdges c) :
    u.val+1=v.val ∨ (u.val+1=c ∧ v.val=0) := by
  unfold cycleEdges at h
  obtain ⟨j,_,he⟩ := List.mem_map.mp h
  have h1 : j=u.val := congrArg Prod.fst he
  have h2 : (j+1)%c=v.val := congrArg Prod.snd he
  rw [h1] at h2
  by_cases hlt : u.val+1<c
  · exact Or.inl (by rwa [Nat.mod_eq_of_lt hlt] at h2)
  · have hu := u.isLt
    have hEq : u.val+1=c := by omega
    rw [hEq,Nat.mod_self] at h2
    exact Or.inr ⟨hEq,h2.symm⟩

theorem contains_cycle_of_sequence {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z) :
    Contains G (pattern c (cycleEdges c)) := by
  refine ⟨z,hz.1.1,?_⟩
  intro u v h
  rcases h.2 with h | h
  · exact cycle_adjacency G hc z hz u v (cycle_edge_step u v h)
  · exact G.symm (cycle_adjacency G hc z hz v u (cycle_edge_step v u h))

/-- Discharge the archived long-cycle hypothesis in the strict-density regime. -/
theorem high13_long_cycle_of_strict_density (G : SimpleGraph (Fin 26))
    (hL : (high G 13).card=13)
    (hm : 42<edgeCount (G.induce (high G 13 : Set (Fin 26)))) :
    ∃ c : Nat, 8≤c ∧ Contains (G.induce (high G 13 : Set (Fin 26))) (pattern c (cycleEdges c)) := by
  let H := G.induce (high G 13 : Set (Fin 26))
  have hn : Fintype.card (high G 13 : Set (Fin 26))=13 :=
    (Fintype.card_coe (high G 13)).trans hL
  obtain ⟨c,hc,p,h8,hp⟩ := dense13_long_cycle8 H hn hm
  exact ⟨c,h8,contains_cycle_of_sequence H hc p hp⟩

#print axioms high13_long_cycle_of_strict_density
end Erdos580
