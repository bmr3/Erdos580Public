import Erdos580.PathExtremalCycle
import Erdos580.RefinedPeeling

namespace Erdos580
open scoped BigOperators

/-- Looplessness sharpens the trivial square bound to twice the
complete-graph edge capacity. -/
theorem internal_cut_capacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) :
    cutEdges G A A ≤ A.card * (A.card-1) := by
  classical
  unfold cutEdges
  calc
    _ ≤ ∑ _x ∈ A, (A.card-1) := by
      apply Finset.sum_le_sum
      intro x hx
      have hsub : neighbors G x ∩ A ⊆ A.erase x := by
        intro y hy
        obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨((mem_neighbors_iff G x y).mp hn).ne.symm,ha⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx] at h
      exact h
    _ = _ := by simp [Nat.mul_comm]

private theorem six_exterior_arithmetic (b u i e r : Nat)
    (hb : b ≤ 6) (hu : u = 6-b) (hi : i ≤ 42)
    (he : e ≤ 3*b) (hr : r ≤ u*(u-1))
    (ht : 76 ≤ i+2*e+r) : b = 6 := by
  interval_cases b <;> subst u <;> norm_num at * <;> omega

/-- Count the edges of the C7 branch, using only the two forbidden
extensions. A vertex touching the cycle has at most three cycle
neighbors, and has no neighbor outside the cycle. In a dense host
all six exterior vertices must touch, the cycle has at least twenty
internal edges, and some exterior vertex has at least two neighbors.
These are the only conditions needed for the near-clique argument. -/
theorem p9_c8_free_cycle7_dense_structure {V : Type*}
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V = 13)
    (hm : 38 ≤ edgeCount G)
    (hp : ¬ ∃ p : Fin 9 → V, PathSequence G p)
    (h8 : ¬ ∃ p : Fin 8 → V, CycleSequence G (by decide) p)
    (z : Fin 7 → V) (hz : CycleSequence G (by decide) z) :
    let C := Finset.univ.image z
    (∀ x ∉ C, cutDegree G C x ≤ 3) ∧
    (∀ x ∉ C, 0 < cutDegree G C x) ∧
    20 ≤ edgeCount (G.induce (C : Set V)) ∧
    (∃ x ∉ C, 2 ≤ cutDegree G C x) := by
  classical
  dsimp only
  let C := Finset.univ.image z
  let R := Cᶜ
  let B := R.filter (fun x => 0 < cutDegree G C x)
  let U := R \ B
  have hc : C.card = 7 := by simp [C,Finset.card_image_of_injective _ hz.1.1]
  have hr : R.card = 6 := by
    change Cᶜ.card = 6
    rw [Finset.card_compl,hn,hc]
  have hBR : B ⊆ R := Finset.filter_subset _ _
  have hbc : B.card ≤ 6 := by
    have h := Finset.card_le_card hBR
    omega
  have hu : U.card = 6-B.card := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset hBR,hr]
  have cap : ∀ x ∉ C, cutDegree G C x ≤ 3 := by
    intro x hx
    have hh := cycle_neighbor_half G (by decide : 0 < 7) z hz x
      (fun i he => hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)) h8
    change 2*cutDegree G C x ≤ 7 at hh
    omega
  have nooutside : ∀ x ∈ B, ∀ y ∈ R, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hpos := (Finset.mem_filter.mp hx).2
    have hxC : x ∉ C := Finset.mem_compl.mp (hBR hx)
    have hyC : y ∉ C := Finset.mem_compl.mp hy
    change 0 < (neighbors G x ∩ C).card at hpos
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨hnv,hvC⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvC
    obtain ⟨p,hp',_⟩ := cycle_append_two_outside G (by decide : 0 < 7) z hz i x y
      (fun j he => hxC (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩))
      (fun j he => hyC (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩))
      hxy.ne (G.symm ((mem_neighbors_iff G _ _).mp hnv)) hxy
    exact hp ⟨p,hp'⟩
  have zeroU : ∀ x ∈ U, cutDegree G C x = 0 := by
    intro x hx
    obtain ⟨hxR,hxB⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    exact hxB (Finset.mem_filter.mpr ⟨hxR,by omega⟩)
  have cross : cutEdges G C R ≤ 3*B.card := by
    have hsplit := cutEdges_split_right G C R B hBR
    have hB := cutEdges_degree_upper G C B 3
      (fun x hx => cap x (Finset.mem_compl.mp (hBR hx)))
    have hU : cutEdges G C U = 0 := by
      rw [cutEdges_symm]
      unfold cutEdges
      exact Finset.sum_eq_zero zeroU
    change cutEdges G C R = cutEdges G C B + cutEdges G C U at hsplit
    omega
  have zeroBR : cutEdges G B R = 0 := by
    unfold cutEdges
    apply Finset.sum_eq_zero
    intro x hx
    unfold cutDegree
    have he : neighbors G x ∩ R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hny,hyR⟩ := Finset.mem_inter.mp hy
      exact nooutside x hx y hyR ((mem_neighbors_iff G _ _).mp hny)
    rw [he,Finset.card_empty]
  have zeroUB : cutEdges G U B = 0 := by
    rw [cutEdges_symm]
    have h := cutEdges_split_right G B R U (Finset.sdiff_subset)
    omega
  have outside : cutEdges G R R ≤ U.card*(U.card-1) := by
    have h1 := cutEdges_split_right G R R B hBR
    rw [cutEdges_symm G R B,zeroBR] at h1
    have h2 := cutEdges_split_right G U R B hBR
    rw [zeroUB] at h2
    rw [cutEdges_symm G R U] at h1
    change cutEdges G U R = 0 + cutEdges G U U at h2
    have h3 := internal_cut_capacity G U
    omega
  have inside := internal_cut_capacity G C
  rw [hc] at inside
  have total : cutEdges G C C + 2*cutEdges G C R + cutEdges G R R = 2*edgeCount G := by
    have hC : (∑ x ∈ C, (neighbors G x).card) =
        cutEdges G C C + cutEdges G C R := by
      unfold cutEdges
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => degree_split G C x)
    have hR : (∑ x ∈ R, (neighbors G x).card) =
        cutEdges G R C + cutEdges G R R := by
      unfold cutEdges
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => degree_split G C x)
    have hs : (∑ x ∈ C, (neighbors G x).card) +
        (∑ x ∈ R, (neighbors G x).card) = 2*edgeCount G := by
      change (∑ x ∈ C, (neighbors G x).card) +
        (∑ x ∈ Cᶜ, (neighbors G x).card) = _
      rw [Finset.sum_add_sum_compl]
      simp only [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
      simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
    rw [hC,hR,cutEdges_symm G R C] at hs
    omega
  have hB6 : B.card = 6 :=
    six_exterior_arithmetic B.card U.card (cutEdges G C C) (cutEdges G C R)
      (cutEdges G R R) hbc hu (by simpa using inside) cross outside (by omega)
  have hU0 : U.card = 0 := by omega
  have hout0 : cutEdges G R R = 0 := by
    rw [hU0] at outside
    omega
  have hBAll : B = R := Finset.eq_of_subset_of_card_le hBR (by omega)
  have hinside : cutEdges G C C = 2*edgeCount (G.induce (C : Set V)) :=
    internal_degree_sum G C
  have hdense : 20 ≤ edgeCount (G.induce (C : Set V)) := by omega
  change (∀ x ∉ C, cutDegree G C x ≤ 3) ∧
    (∀ x ∉ C, 0 < cutDegree G C x) ∧
    20 ≤ edgeCount (G.induce (C : Set V)) ∧
    (∃ x ∉ C, 2 ≤ cutDegree G C x)
  refine ⟨cap,?_,hdense,?_⟩
  · intro x hx
    have hxB : x ∈ B := by rw [hBAll]; exact Finset.mem_compl.mpr hx
    exact (Finset.mem_filter.mp hxB).2
  · by_contra h
    have hc' := cutEdges_degree_upper G C R 1 (by
      intro x hx
      have hh : ¬ 2 ≤ cutDegree G C x := fun h2 =>
        h ⟨x,Finset.mem_compl.mp hx,h2⟩
      omega)
    rw [hr] at hc'
    omega

#print axioms internal_cut_capacity
#print axioms p9_c8_free_cycle7_dense_structure
end Erdos580
