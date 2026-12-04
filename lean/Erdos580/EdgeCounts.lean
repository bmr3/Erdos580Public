import Erdos580.Normalization

namespace Erdos580
open scoped BigOperators
section
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutDegree (G : SimpleGraph V) (A : Finset V) (x : V) : Nat :=
  ((neighbors G x) ∩ A).card

theorem neighbors_eq_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    neighbors G x = G.neighborFinset x := by
  ext y
  simp [mem_neighbors_iff]

theorem cutDegree_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (x : V) :
    cutDegree G A x = ∑ y ∈ A, if G.Adj x y then (1 : Nat) else 0 := by
  classical
  have h : neighbors G x ∩ A = A.filter (fun y => G.Adj x y) := by
    ext y
    simp [mem_neighbors_iff,and_comm]
  unfold cutDegree
  rw [h, ← Finset.sum_filter]
  simp

theorem cutSum_symm (G : SimpleGraph V) (A B : Finset V) :
    (∑ x ∈ A, cutDegree G B x) = ∑ y ∈ B, cutDegree G A y := by
  classical
  simp only [cutDegree_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : G.Adj x y
  · simp [h,G.symm h]
  · have h' : ¬ G.Adj y x := fun h' => h (G.symm h')
    simp [h,h']

theorem degree_split (G : SimpleGraph V) (A : Finset V) (x : V) :
    (neighbors G x).card = cutDegree G A x + cutDegree G Aᶜ x := by
  classical
  have h : neighbors G x ∩ Aᶜ = neighbors G x \ A := by
    ext y
    simp
  have hh := Finset.card_sdiff_add_card_inter (neighbors G x) A
  unfold cutDegree
  rw [h]
  omega

theorem cutDegree_zero_of_independent (G : SimpleGraph V) (A : Finset V)
    (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (x : V) (hx : x ∈ A) :
    cutDegree G A x = 0 := by
  classical
  rw [cutDegree_eq_sum]
  apply Finset.sum_eq_zero
  intro y hy
  simp [hi x hx y hy]

/-- Instance-independent cardinality of the neighbor set. -/
theorem degree_eq_ncard {W : Type*} (K : SimpleGraph W) (v : W)
    [Fintype (K.neighborSet v)] :
    K.degree v = (K.neighborSet v).ncard := by
  calc
    K.degree v = (K.neighborSet v).toFinset.card := rfl
    _ = (K.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm

theorem induced_degree_eq_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (x : (A : Set V)) :
    (G.induce (A : Set V)).degree x = cutDegree G A x := by
  classical
  have h := congrArg Finset.card (G.map_neighborFinset_induce (s := (A : Set V)) x)
  simp only [Finset.card_map, Finset.toFinset_coe,
    SimpleGraph.card_neighborFinset_eq_degree, degree_eq_ncard] at h
  simpa only [cutDegree, neighbors_eq_neighborFinset, degree_eq_ncard] using h

theorem internal_degree_sum (G : SimpleGraph V) (A : Finset V) :
    (∑ x ∈ A, cutDegree G A x) = 2 * edgeCount (G.induce (A : Set V)) := by
  classical
  rw [Finset.sum_subtype A (fun _ => Iff.rfl)]
  calc
    (∑ x : (A : Set V), cutDegree G A x) =
        ∑ x : (A : Set V), (G.induce (A : Set V)).degree x := by
          apply Finset.sum_congr rfl
          intro x _
          exact (induced_degree_eq_cut G A x).symm
    _ = 2 * edgeCount (G.induce (A : Set V)) := by
          simpa [edgeCount] using (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges

/-- Equation (1) of the manuscript, derived from an actual graph and
    the independent-complement and high-degree hypotheses. -/
theorem normalized_edge_counts (G : SimpleGraph V) (L : Finset V) (k : Nat)
    (hL : L.card = k)
    (hdeg : ∀ x ∈ L, (neighbors G x).card = k)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y) :
    2 * edgeCount (G.induce (L : Set V)) +
        (∑ x ∈ L, cutDegree G Lᶜ x) = k*k ∧
    edgeCount G + edgeCount (G.induce (L : Set V)) = k*k := by
  classical
  have hLsum : (∑ x ∈ L, (neighbors G x).card) = k*k := by
    calc
      (∑ x ∈ L, (neighbors G x).card) = ∑ x ∈ L, k := by
        apply Finset.sum_congr rfl
        exact hdeg
      _ = k*k := by simp [hL, Nat.mul_comm]
  have hparts : (∑ x ∈ L, (neighbors G x).card) =
      (∑ x ∈ L, cutDegree G L x) + ∑ x ∈ L, cutDegree G Lᶜ x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact degree_split G L x
  have hinside := internal_degree_sum G L
  have hSsum : (∑ x ∈ Lᶜ, (neighbors G x).card) =
      ∑ x ∈ Lᶜ, cutDegree G L x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [degree_split G L x, cutDegree_zero_of_independent G Lᶜ hind x hx, Nat.add_zero]
  have hcross := cutSum_symm G L Lᶜ
  have htotal : (∑ x ∈ L, (neighbors G x).card) +
      (∑ x ∈ Lᶜ, (neighbors G x).card) = 2 * edgeCount G := by
    rw [Finset.sum_add_sum_compl]
    simp only [neighbors_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  omega

end
#print axioms normalized_edge_counts
end Erdos580
