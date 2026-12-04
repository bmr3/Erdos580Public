import Erdos580.Basic

namespace Erdos580

section
variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp] theorem mem_neighbors_iff (G : SimpleGraph V) (u v : V) :
    v ∈ neighbors G u ↔ G.Adj u v := by
  classical
  simp [neighbors]

@[simp] theorem mem_high_iff (G : SimpleGraph V) (k : Nat) (v : V) :
    v ∈ high G k ↔ k ≤ (neighbors G v).card := by
  classical
  simp [high]

theorem contains_mono {G H : SimpleGraph V} {W : Type*} {T : SimpleGraph W}
    (h : H ≤ G) (ht : Contains H T) : Contains G T := by
  obtain ⟨f, hf, ha⟩ := ht
  refine ⟨f, hf, ?_⟩
  intro u v huv
  exact h (ha huv)

/-- Delete a single unordered edge. -/
def erasePair (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := by
    intro u v h
    refine ⟨G.symm h.1, ?_⟩
    intro hn
    rcases hn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact h.2 (Or.inr ⟨h₂,h₁⟩)
    · exact h.2 (Or.inl ⟨h₂,h₁⟩)
  loopless := ⟨fun u h => h.1.ne rfl⟩

theorem erasePair_le (G : SimpleGraph V) (x y : V) :
    erasePair G x y ≤ G := by
  intro u v h
  exact h.1

theorem erasePair_lt (G : SimpleGraph V) (x y : V) (hxy : G.Adj x y) :
    erasePair G x y < G := by
  apply lt_of_le_of_ne (erasePair_le G x y)
  intro he
  have h : (erasePair G x y).Adj x y := by rw [he]; exact hxy
  exact h.2 (Or.inl ⟨rfl,rfl⟩)

theorem neighbors_erase_left (G : SimpleGraph V) (x y : V) (hne : x ≠ y) :
    neighbors (erasePair G x y) x = (neighbors G x).erase y := by
  ext z
  simp only [mem_neighbors_iff, Finset.mem_erase]
  change (G.Adj x z ∧ ¬ ((x=x ∧ z=y) ∨ (x=y ∧ z=x))) ↔ z ≠ y ∧ G.Adj x z
  simp [hne, and_comm]

theorem neighbors_erase_right (G : SimpleGraph V) (x y : V) (hne : x ≠ y) :
    neighbors (erasePair G x y) y = (neighbors G y).erase x := by
  ext z
  simp only [mem_neighbors_iff, Finset.mem_erase]
  change (G.Adj y z ∧ ¬ ((y=x ∧ z=y) ∨ (y=y ∧ z=x))) ↔ z ≠ x ∧ G.Adj y z
  simp [Ne.symm hne, and_comm]

theorem neighbors_erase_other (G : SimpleGraph V) (x y z : V)
    (hx : z ≠ x) (hy : z ≠ y) :
    neighbors (erasePair G x y) z = neighbors G z := by
  ext w
  simp [mem_neighbors_iff, erasePair, hx, hy]

theorem degree_erase_loss (G : SimpleGraph V) (x y z : V) (hne : x ≠ y) :
    (neighbors G z).card ≤ (neighbors (erasePair G x y) z).card + 1 := by
  by_cases hx : z=x
  · subst z
    rw [neighbors_erase_left G x y hne]
    have h : (neighbors G x).card - 1 ≤ ((neighbors G x).erase y).card :=
      Finset.pred_card_le_card_erase
    omega
  by_cases hy : z=y
  · subst z
    rw [neighbors_erase_right G x y hne]
    have h : (neighbors G y).card - 1 ≤ ((neighbors G y).erase x).card :=
      Finset.pred_card_le_card_erase
    omega
  rw [neighbors_erase_other G x y z hx hy]
  omega

theorem high_survives_other (G : SimpleGraph V) (k : Nat) (x y z : V)
    (hx : z ≠ x) (hy : z ≠ y) (hz : z ∈ high G k) :
    z ∈ high (erasePair G x y) k := by
  rw [mem_high_iff, neighbors_erase_other G x y z hx hy]
  exact (mem_high_iff G k z).mp hz

def SafeEndpoint (G : SimpleGraph V) (k : Nat) (v : V) : Prop :=
  v ∉ high G k ∨ k < (neighbors G v).card

theorem high_survives_safe (G : SimpleGraph V) (k : Nat) (x y z : V)
    (hne : x ≠ y) (hz : z ∈ high G k) (hs : SafeEndpoint G k z) :
    z ∈ high (erasePair G x y) k := by
  rcases hs with hn | hbig
  · exact False.elim (hn hz)
  · rw [mem_high_iff]
    have h := degree_erase_loss G x y z hne
    omega

theorem high_loss_two (G : SimpleGraph V) (k : Nat) (x y : V) :
    (high G k).card ≤ (high (erasePair G x y) k).card + 2 := by
  classical
  have hs : high G k ⊆ insert x (insert y (high (erasePair G x y) k)) := by
    intro z hz
    by_cases hx : z=x
    · subst z; simp
    by_cases hy : z=y
    · subst z; simp
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (high_survives_other G k x y z hx hy hz))
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_insert_le x (insert y (high (erasePair G x y) k))
  have h₃ := Finset.card_insert_le y (high (erasePair G x y) k)
  omega

theorem high_loss_one (G : SimpleGraph V) (k : Nat) (x y : V)
    (hne : x ≠ y) (hsafe : SafeEndpoint G k x) :
    (high G k).card ≤ (high (erasePair G x y) k).card + 1 := by
  classical
  have hs : high G k ⊆ insert y (high (erasePair G x y) k) := by
    intro z hz
    by_cases hy : z=y
    · subst z; simp
    apply Finset.mem_insert_of_mem
    by_cases hx : z=x
    · subst z
      exact high_survives_safe G k x y x hne hz hsafe
    exact high_survives_other G k x y z hx hy hz
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

theorem high_loss_zero (G : SimpleGraph V) (k : Nat) (x y : V)
    (hne : x ≠ y) (hsx : SafeEndpoint G k x) (hsy : SafeEndpoint G k y) :
    (high G k).card ≤ (high (erasePair G x y) k).card := by
  apply Finset.card_le_card
  intro z hz
  by_cases hx : z=x
  · subst z
    exact high_survives_safe G k x y x hne hz hsx
  by_cases hy : z=y
  · subst z
    exact high_survives_safe G k x y y hne hz hsy
  exact high_survives_other G k x y z hx hy hz

noncomputable def edgeCount (G : SimpleGraph V) : Nat := by
  classical
  exact G.edgeFinset.card

theorem edgeCount_strict {G H : SimpleGraph V} (h : H < G) :
    edgeCount H < edgeCount G := by
  classical
  exact Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono h)

theorem exists_edge_minimal (G : SimpleGraph V) (k : Nat)
    (hG : k ≤ (high G k).card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ k ≤ (high H k).card ∧
      ∀ x y : V, H.Adj x y → (high (erasePair H x y) k).card < k := by
  classical
  let P : Nat → Prop := fun m => ∃ H : SimpleGraph V,
    H ≤ G ∧ k ≤ (high H k).card ∧ edgeCount H = m
  have hp : ∃ m, P m := ⟨edgeCount G, G, le_rfl, hG, rfl⟩
  obtain ⟨H, hHG, hH, hmin⟩ := Nat.find_spec hp
  refine ⟨H, hHG, hH, ?_⟩
  intro x y hxy
  by_contra hn
  have hlarge : k ≤ (high (erasePair H x y) k).card := by omega
  have hsmall : edgeCount (erasePair H x y) < Nat.find hp := by
    rw [← hmin]
    exact edgeCount_strict (erasePair_lt H x y hxy)
  exact Nat.find_min hp hsmall ⟨erasePair H x y, (erasePair_le H x y).trans hHG, hlarge, rfl⟩

theorem contains_of_clique (G : SimpleGraph V) (A : Finset V) (t : Nat)
    (ht : t ≤ A.card)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (T : SimpleGraph (Fin t)) : Contains G T := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq ht
  let e : B ≃ Fin t := Finset.equivFinOfCardEq hB
  let f : Fin t → V := fun i => (e.symm i).val
  have hf : Function.Injective f := by
    intro a b hab
    apply e.symm.injective
    exact Subtype.ext hab
  refine ⟨f, hf, ?_⟩
  intro u v huv
  exact hclique (f u) (hBA (e.symm u).property) (f v) (hBA (e.symm v).property)
    (fun he => huv.ne (hf he))

/-- Normalize a counterexample by deleting edges, preserving the degree condition.
    The proof is uniform in the host type and tree order. -/
theorem normalize_counterexample (G : SimpleGraph V) (k t : Nat)
    (hk : 0 < k) (ht : t ≤ k) (T : SimpleGraph (Fin t))
    (hG : k ≤ (high G k).card) (hnot : ¬ Contains G T) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ Contains H T ∧
      (high H k).card = k ∧
      (∀ x ∈ high H k, (neighbors H x).card = k) ∧
      (∀ x y, x ∉ high H k → y ∉ high H k → ¬ H.Adj x y) := by
  classical
  obtain ⟨H, hHG, hH, hmin⟩ := exists_edge_minimal G k hG
  have habsent : ¬ Contains H T := fun hh => hnot (contains_mono hHG hh)
  have hex : ∃ x y, H.Adj x y := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (high H k).card by omega)
    have hd := (mem_high_iff H k x).mp hx
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (neighbors H x).card by omega)
    exact ⟨x,y,(mem_neighbors_iff H x y).mp hy⟩
  have hupper : (high H k).card ≤ k+1 := by
    obtain ⟨x,y,hxy⟩ := hex
    have h₁ := high_loss_two H k x y
    have h₂ := hmin x y hxy
    omega
  have hcard : (high H k).card = k := by
    by_contra hn
    have heq : (high H k).card = k+1 := by omega
    have hends : ∀ x y, H.Adj x y → x ∈ high H k ∧ y ∈ high H k := by
      intro x y hxy
      constructor
      · by_contra hx
        have h₁ := high_loss_one H k x y hxy.ne (Or.inl hx)
        have h₂ := hmin x y hxy
        omega
      · by_contra hy
        have h₁ := high_loss_one H k y x hxy.ne.symm (Or.inl hy)
        have h₂ := hmin y x (H.symm hxy)
        omega
    have hclique : ∀ x ∈ high H k, ∀ y ∈ high H k, x ≠ y → H.Adj x y := by
      intro x hx y hy hne
      have hsub : neighbors H x ⊆ (high H k).erase x := by
        intro z hz
        have he := (mem_neighbors_iff H x z).mp hz
        exact Finset.mem_erase.mpr ⟨he.ne.symm, (hends x z he).2⟩
      have hdeg := (mem_high_iff H k x).mp hx
      have hc : ((high H k).erase x).card = k := by
        rw [Finset.card_erase_of_mem hx, heq]
        omega
      have heN := Finset.eq_of_subset_of_card_le hsub (show ((high H k).erase x).card ≤ (neighbors H x).card by omega)
      apply (mem_neighbors_iff H x y).mp
      rw [heN]
      exact Finset.mem_erase.mpr ⟨hne.symm, hy⟩
    exact habsent (contains_of_clique H (high H k) t (by omega) hclique T)
  refine ⟨H,hHG,habsent,hcard,?_,?_⟩
  · intro x hx
    have hd := (mem_high_iff H k x).mp hx
    by_contra hn
    have hbig : k < (neighbors H x).card := by omega
    obtain ⟨y,hy,hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (high H k).card < (neighbors H x).card by omega)
    have hxy := (mem_neighbors_iff H x y).mp hy
    have h₁ := high_loss_zero H k x y hxy.ne (Or.inr hbig) (Or.inl hyn)
    have h₂ := hmin x y hxy
    omega
  · intro x y hx hy hxy
    have h₁ := high_loss_zero H k x y hxy.ne (Or.inl hx) (Or.inl hy)
    have h₂ := hmin x y hxy
    omega

end
#print axioms normalize_counterexample
end Erdos580
