import Erdos580.Extremal548
import Erdos580.BipartitePeeling

namespace Erdos580
section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exact graph edge count of H plus one external vertex. -/
theorem induced_insert_edge_count (G : SimpleGraph V) (L : Finset V)
    (s : V) (hs : s ∉ L) :
    edgeCount (G.induce ((insert s L : Finset V) : Set V)) =
      edgeCount (G.induce (L : Set V)) + cutDegree G L s := by
  classical
  let K := insert s L
  have he : K.erase s=L := by simp [K,hs]
  have hmem : s ∈ K := by simp [K]
  have hself : cutDegree G K s = cutDegree G L s := by
    unfold cutDegree
    congr 1
    ext y
    simp only [Finset.mem_inter,mem_neighbors_iff,K,Finset.mem_insert]
    constructor
    · rintro ⟨hy,hy'⟩
      rcases hy' with rfl | hyL
      · exact False.elim (hy.ne rfl)
      · exact ⟨hy,hyL⟩
    · rintro ⟨hy,hyL⟩
      exact ⟨hy,Or.inr hyL⟩
  have h1 := cutEdges_erase_left G K K s hmem
  have h2 := cutEdges_erase_right G L K s hmem
  rw [he,hself] at h1
  rw [he] at h2
  have h3 := internal_degree_sum G K
  have h4 := internal_degree_sum G L
  change cutEdges G K K = 2*edgeCount (G.induce (K : Set V)) at h3
  change cutEdges G L L = 2*edgeCount (G.induce (L : Set V)) at h4
  change edgeCount (G.induce (K : Set V)) =
    edgeCount (G.induce (L : Set V)) + cutDegree G L s
  omega

theorem edgeCount_eq_ncard (G : SimpleGraph V) :
    edgeCount G = G.edgeSet.ncard := by
  classical
  unfold edgeCount SimpleGraph.edgeFinset
  exact (Set.ncard_eq_toFinset_card' _).symm

end

/-- Strict-density version of the external-vertex step of Lemma 4.1.
The equality case requires the separate extremal characterization. -/
theorem external_vertex_core_of_strict_density
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) (hF : F.IsTree)
    (L : Finset V) (s : V) (hs : s ∉ L)
    (hf : 2 ≤ Fintype.card W)
    (hd : (Fintype.card W-2)*(L.card+1) <
      2*(edgeCount (G.induce (L : Set V))+cutDegree G L s)) :
    Contains (G.induce ((insert s L : Finset V) : Set V)) F := by
  classical
  let K := insert s L
  have hk : K.card=L.card+1 := Finset.card_insert_of_notMem hs
  have hcard : Fintype.card (K : Set V) = L.card+1 := by
    simpa using hk
  by_contra hno
  change ¬ Contains (G.induce (K : Set V)) F at hno
  have hh := tree_free_edge_bound F hF hf (G.induce (K : Set V))
    (by omega) hno
  rw [← edgeCount_eq_ncard,hcard] at hh
  have he := induced_insert_edge_count G L s hs
  change edgeCount (G.induce (K : Set V)) =
    edgeCount (G.induce (L : Set V))+cutDegree G L s at he
  omega

#print axioms induced_insert_edge_count
#print axioms external_vertex_core_of_strict_density
end Erdos580
