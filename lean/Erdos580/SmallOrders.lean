import Erdos580.LeafExtension

namespace Erdos580

/-- Any graph whose edges are incident to a common vertex can be embedded
at a vertex of sufficiently large degree. -/
theorem contains_of_star_center {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (p : W) (v : V) (hd : Fintype.card W ≤ (neighbors G v).card)
    (hp : ∀ x y, T.Adj x y → x = p ∨ y = p) : Contains G T := by
  classical
  let f : W → V := fun _ => v
  apply restore_leaves G T {p} f
  constructor
  · intro x hx y hy _
    have hx' : x = p := Finset.mem_singleton.mp hx
    have hy' : y = p := Finset.mem_singleton.mp hy
    exact hx'.trans hy'.symm
  · intro x hx y hy hxy
    have hx' : x = p := Finset.mem_singleton.mp hx
    have hy' : y = p := Finset.mem_singleton.mp hy
    exact False.elim (hxy.ne (hx'.trans hy'.symm))
  · intro x hx
    refine ⟨p, Finset.mem_singleton_self p, ?_, hd⟩
    intro y hxy
    rcases hp x y hxy with h | h
    · exact False.elim (hx (Finset.mem_singleton.mpr h))
    · exact h

theorem pair_center1 : ∀ x y : Fin 1, x ≠ y → x = 0 ∨ y = 0 := by decide
theorem pair_center2 : ∀ x y : Fin 2, x ≠ y → x = 0 ∨ y = 0 := by decide

theorem missing_pair_center3 : ∀ x y : Fin 3, x ≠ y →
    ∃ p : Fin 3, ∀ u v : Fin 3, u ≠ v → u ≠ p → v ≠ p →
      (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by native_decide

theorem tree_three_not_complete (T : SimpleGraph (Fin 3)) (hT : T.IsTree) :
    T ≠ ⊤ := by
  classical
  intro h
  subst T
  have ht := hT.card_edgeFinset
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at ht
  norm_num at ht

theorem small_tree_center (t : Nat) (h₁ : 1 ≤ t) (h₃ : t ≤ 3)
    (T : SimpleGraph (Fin t)) (hT : T.IsTree) :
    ∃ p : Fin t, ∀ x y, T.Adj x y → x = p ∨ y = p := by
  classical
  interval_cases t
  · exact ⟨0, fun x y h => pair_center1 x y h.ne⟩
  · exact ⟨0, fun x y h => pair_center2 x y h.ne⟩
  · have hmiss : ∃ x y : Fin 3, x ≠ y ∧ ¬ T.Adj x y := by
      by_contra h
      push_neg at h
      apply tree_three_not_complete T hT
      ext x y
      constructor
      · intro ha
        exact (SimpleGraph.top_adj x y).mpr ha.ne
      · intro ha
        exact h x y ((SimpleGraph.top_adj x y).mp ha)
    obtain ⟨x,y,hne,hno⟩ := hmiss
    obtain ⟨p,hp⟩ := missing_pair_center3 x y hne
    refine ⟨p,?_⟩
    intro u v huv
    by_cases hu : u = p
    · exact Or.inl hu
    by_cases hv : v = p
    · exact Or.inr hv
    exfalso
    rcases hp u v huv.ne hu hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hno huv
    · exact hno (T.symm huv)

/-- All trees with at most three vertices satisfy the conjecture for every host order. -/
theorem contains_small_tree (n t : Nat) (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin t)) (hT : T.IsTree)
    (ht : 1 ≤ t) (h3 : t ≤ 3) (htn : t ≤ n/2)
    (hG : (n+1)/2 ≤ (high G ((n+1)/2)).card) : Contains G T := by
  classical
  have hpos : 0 < (high G ((n+1)/2)).card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have hd := (mem_high_iff G ((n+1)/2) v).mp hv
  obtain ⟨p,hp⟩ := small_tree_center t ht h3 T hT
  apply contains_of_star_center G T p v ?_ hp
  simp only [Fintype.card_fin]
  omega

/-- Unconditional base cases of the actual problem, not of a surrogate encoding. -/
theorem target7 : ∀ n : Nat, 1 ≤ n → n ≤ 7 → Statement n := by
  intro n hn h7 G hG t ht htn T hT
  exact contains_small_tree n t G T hT ht (by omega) htn hG

#print axioms contains_of_star_center
#print axioms small_tree_center
#print axioms target7
end Erdos580
