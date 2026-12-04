import Erdos580.CoreExtension
import Erdos580.EdgeCounts

namespace Erdos580

/-- A low-side common neighbor is forced by the internal degree sum.
Unlike a general common-neighbor lemma, the image is guaranteed to be
outside the entire high side, so it is free in a high-side embedding. -/
theorem common_low_of_internal_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) (k : Nat) (x y : V)
    (hS : Lᶜ.card = k)
    (hx : k ≤ (neighbors G x).card) (hy : k ≤ (neighbors G y).card)
    (h : cutDegree G L x + cutDegree G L y < k) :
    ∃ s ∉ L, G.Adj x s ∧ G.Adj y s := by
  classical
  let X := neighbors G x ∩ Lᶜ
  let Y := neighbors G y ∩ Lᶜ
  have hX : X ⊆ Lᶜ := Finset.inter_subset_right
  have hY : Y ⊆ Lᶜ := Finset.inter_subset_right
  have hdx := degree_split G L x
  have hdy := degree_split G L y
  have hx' : X.card = cutDegree G Lᶜ x := rfl
  have hy' : Y.card = cutDegree G Lᶜ y := rfl
  obtain ⟨s,hsx,hsy⟩ := common_neighbor X Y Lᶜ hX hY (by omega)
  exact ⟨s,Finset.mem_compl.mp (hX hsx),
    (mem_neighbors_iff G x s).mp (Finset.mem_inter.mp hsx).1,
    (mem_neighbors_iff G y s).mp (Finset.mem_inter.mp hsy).1⟩

/-- A missing non-parent core vertex with two possible neighbors can
be restored through the low side. The remaining leaves are restored
greedily. This applies to arbitrary tree orders and also to disconnected
partial cores; only the two internal degrees matter. -/
theorem contains_of_core_bridge {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (L : Finset V) (k : Nat) (A : Finset W) (v a b : W) (f : W → V)
    (hS : Lᶜ.card = k) (hsize : Fintype.card W ≤ k)
    (hdeg : ∀ x ∈ L, k ≤ (neighbors G x).card)
    (hv : v ∉ A) (ha : a ∈ A) (hb : b ∈ A)
    (hin : ∀ u ∈ A, f u ∈ L)
    (hinj : Set.InjOn f (A : Set W))
    (hedges : ∀ u ∈ A, ∀ w ∈ A, T.Adj u w → G.Adj (f u) (f w))
    (hbridge : ∀ w, T.Adj v w → w = a ∨ w = b)
    (hleaves : ∀ w, w ∉ insert v A → ∃ p ∈ A, ∀ z, T.Adj w z → z = p)
    (hbudget : cutDegree G L (f a) + cutDegree G L (f b) < k) :
    Contains G T := by
  classical
  obtain ⟨s,hs,hsa,hsb⟩ := common_low_of_internal_degree_sum G L k (f a) (f b)
    hS (hdeg _ (hin a ha)) (hdeg _ (hin b hb)) hbudget
  let g := Function.update f v s
  have hgv : g v = s := by simp [g]
  have hgA : ∀ u ∈ A, g u = f u := by
    intro u hu
    have hne : u ≠ v := fun h => hv (h ▸ hu)
    simp [g,Function.update_of_ne hne]
  apply restore_leaves G T (insert v A) g
  constructor
  · intro u hu w hw he
    change u ∈ insert v A at hu
    change w ∈ insert v A at hw
    rcases Finset.mem_insert.mp hu with huv | huA
    · subst u
      rcases Finset.mem_insert.mp hw with hwv | hwA
      · subst w
        rfl
      · rw [hgv,hgA w hwA] at he
        exact False.elim (hs (he.symm ▸ hin w hwA))
    · rcases Finset.mem_insert.mp hw with hwv | hwA
      · subst w
        rw [hgA u huA,hgv] at he
        exact False.elim (hs (he ▸ hin u huA))
      · exact hinj huA hwA (by simpa only [hgA u huA,hgA w hwA] using he)
  · intro u hu w hw h
    rcases Finset.mem_insert.mp hu with huv | huA
    · subst u
      rcases Finset.mem_insert.mp hw with hwv | hwA
      · subst w
        exact False.elim (h.ne rfl)
      · rw [hgv,hgA w hwA]
        rcases hbridge w h with hwa | hwb
        · rw [hwa]
          exact G.symm hsa
        · rw [hwb]
          exact G.symm hsb
    · rcases Finset.mem_insert.mp hw with hwv | hwA
      · subst w
        rw [hgA u huA,hgv]
        rcases hbridge u (T.symm h) with hua | hub
        · rw [hua]
          exact hsa
        · rw [hub]
          exact hsb
      · rw [hgA u huA,hgA w hwA]
        exact hedges u huA w hwA h
  · intro w hw
    obtain ⟨p,hp,hunique⟩ := hleaves w hw
    refine ⟨p,Finset.mem_insert_of_mem hp,hunique,?_⟩
    rw [hgA p hp]
    exact hsize.trans (hdeg _ (hin p hp))

/-- If a normalized host avoids the tree, every such partial embedding
forces an internal degree sum of at least k. This is an obstruction
that can be reused in the order-28 extension without any enumeration. -/
theorem core_bridge_obstruction {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (L : Finset V) (k : Nat) (A : Finset W) (v a b : W) (f : W → V)
    (hS : Lᶜ.card = k) (hsize : Fintype.card W ≤ k)
    (hdeg : ∀ x ∈ L, k ≤ (neighbors G x).card)
    (hv : v ∉ A) (ha : a ∈ A) (hb : b ∈ A)
    (hin : ∀ u ∈ A, f u ∈ L)
    (hinj : Set.InjOn f (A : Set W))
    (hedges : ∀ u ∈ A, ∀ w ∈ A, T.Adj u w → G.Adj (f u) (f w))
    (hbridge : ∀ w, T.Adj v w → w = a ∨ w = b)
    (hleaves : ∀ w, w ∉ insert v A → ∃ p ∈ A, ∀ z, T.Adj w z → z = p)
    (hfree : ¬ Contains G T) :
    k ≤ cutDegree G L (f a) + cutDegree G L (f b) := by
  by_contra h
  exact hfree (contains_of_core_bridge G T L k A v a b f hS hsize hdeg
    hv ha hb hin hinj hedges hbridge hleaves (by omega))

#print axioms common_low_of_internal_degree_sum
#print axioms contains_of_core_bridge
#print axioms core_bridge_obstruction
end Erdos580
