import Erdos580.EdgeCounts

namespace Erdos580.Equality
open scoped BigOperators

/-- If no induced path on three vertices occurs, the closed neighborhoods
are the components, expressed without any choice of component labels. -/
noncomputable def closedNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Finset V :=
  insert v (neighbors G v)

theorem mem_closedNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v w : V) :
    w ∈ closedNbr G v ↔ w=v ∨ G.Adj v w := by
  simp [closedNbr,mem_neighbors_iff]

theorem closedNbr_eq_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hlocal : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z)
    {v w : V} (h : G.Adj v w) :
    closedNbr G v = closedNbr G w := by
  have hsub : ∀ x y, G.Adj x y → closedNbr G x ⊆ closedNbr G y := by
    intro x y hxy z hz
    apply (mem_closedNbr G y z).mpr
    rcases (mem_closedNbr G x z).mp hz with rfl | hxz
    · exact Or.inr (G.symm hxy)
    · by_cases he : z=y
      · exact Or.inl he
      · exact Or.inr (hlocal y x z (G.symm hxy) hxz (Ne.symm he))
  exact Finset.Subset.antisymm (hsub v w h) (hsub w v (G.symm h))

theorem closedNbr_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hlocal : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z)
    {v w : V} (h : w ∈ closedNbr G v) :
    closedNbr G v = closedNbr G w := by
  rcases (mem_closedNbr G v w).mp h with rfl | h
  · rfl
  · exact closedNbr_eq_of_adj G hlocal h

/-- A genuine partition into equal-sized cliques; this is the last
graph-theoretic step of equality once induced P3 has been excluded. -/
theorem uniform_clique_partition_of_no_inducedP3
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : Nat)
    (hreg : ∀ v, (neighbors G v).card=d)
    (hlocal : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z) :
    ∃ C : Finset (Finset V),
      (C : Set (Finset V)).PairwiseDisjoint id ∧
      C.biUnion id = Finset.univ ∧
      (∀ A ∈ C, A.card=d+1) ∧
      (∀ A ∈ C, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
      (∀ A ∈ C, ∀ x ∈ A, ∀ y, y ∉ A → ¬ G.Adj x y) := by
  classical
  let C := (Finset.univ : Finset V).image (closedNbr G)
  refine ⟨C,?_,?_,?_,?_,?_⟩
  · intro A hA B hB hne
    change A ∈ C at hA
    change B ∈ C at hB
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply hne
    exact (closedNbr_eq_of_mem G hlocal hx).trans
      (closedNbr_eq_of_mem G hlocal hy).symm
  · ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    exact ⟨closedNbr G x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,
      (mem_closedNbr G x x).mpr (Or.inl rfl)⟩
  · intro A hA
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    unfold closedNbr
    rw [Finset.card_insert_of_notMem,hreg]
    intro h
    exact ((mem_neighbors_iff G v v).mp h).ne rfl
  · intro A hA x hx y hy hxy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    rw [closedNbr_eq_of_mem G hlocal hx] at hy
    exact ((mem_closedNbr G x y).mp hy).resolve_left hxy.symm
  · intro A hA x hx y hy ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    apply hy
    rw [closedNbr_eq_of_mem G hlocal hx]
    exact (mem_closedNbr G x y).mpr (Or.inr ha)

/-- A regular graph with no induced P3 has order divisible by d+1. -/
theorem order_dvd_of_no_inducedP3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : Nat)
    (hreg : ∀ v, (neighbors G v).card=d)
    (hlocal : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z) :
    d+1 ∣ Fintype.card V := by
  classical
  obtain ⟨C,hd,hu,hc,_,_⟩ := uniform_clique_partition_of_no_inducedP3 G d hreg hlocal
  refine ⟨C.card,?_⟩
  have h := Finset.card_biUnion hd
  change (C.biUnion id).card = ∑ A ∈ C, A.card at h
  rw [hu,Finset.card_univ] at h
  calc
    Fintype.card V = ∑ A ∈ C, A.card := h
    _ = ∑ A ∈ C, (d+1) := Finset.sum_congr rfl hc
    _ = (d+1)*C.card := by simp [Nat.mul_comm]

#print axioms closedNbr_eq_of_adj
#print axioms uniform_clique_partition_of_no_inducedP3
#print axioms order_dvd_of_no_inducedP3
end Erdos580.Equality
