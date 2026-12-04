import Erdos580.MarkedLeaves

namespace Erdos580

/-- Restore a block of leaves of the induced intermediate tree into X. Only marked target vertices
can occupy X; the degree budget is the number of marked vertices, rather
than the order of the whole tree. All original images are preserved. -/
theorem extend_relative_leaf_block {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A B M : Finset W) (X : Finset V) (f : W → V)
    (hAB : A ⊆ B)
    (hinj : Set.InjOn f (A : Set W))
    (hedges : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v → G.Adj (f u) (f v))
    (hmark : ∀ u ∈ A, f u ∈ X → u ∈ M)
    (hnew : ∀ x ∈ B, x ∉ A → x ∈ M)
    (hparent : ∀ x ∈ B, x ∉ A → ∃ p ∈ A,
      (∀ y ∈ B, T.Adj x y → y=p) ∧ M.card ≤ cutDegree G X (f p)) :
    ∃ g : W → V, Set.InjOn g (B : Set W) ∧
      (∀ u ∈ B, ∀ v ∈ B, T.Adj u v → G.Adj (g u) (g v)) ∧
      (∀ u ∈ A, g u=f u) ∧
      (∀ u ∈ B, g u ∈ X → u ∈ M) ∧
      (∀ u ∈ B, u ∉ A → g u ∈ X) := by
  classical
  have go : ∀ n : Nat, ∀ (C : Finset W) (g : W → V),
      B.card-C.card=n → A ⊆ C → C ⊆ B →
      Set.InjOn g (C : Set W) →
      (∀ u ∈ C, ∀ v ∈ C, T.Adj u v → G.Adj (g u) (g v)) →
      (∀ u ∈ A, g u=f u) →
      (∀ u ∈ C, g u ∈ X → u ∈ M) →
      (∀ u ∈ C, u ∉ A → g u ∈ X) →
      ∃ g' : W → V, Set.InjOn g' (B : Set W) ∧
        (∀ u ∈ B, ∀ v ∈ B, T.Adj u v → G.Adj (g' u) (g' v)) ∧
        (∀ u ∈ A, g' u=f u) ∧
        (∀ u ∈ B, g' u ∈ X → u ∈ M) ∧
        (∀ u ∈ B, u ∉ A → g' u ∈ X) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C g hn hAC hCB hgi hge hkeep hgm hadded
      by_cases hfull : B ⊆ C
      · have he : B=C := Finset.Subset.antisymm hfull hCB
        subst C
        exact ⟨g,hgi,hge,hkeep,hgm,hadded⟩
      have hex : ∃ x ∈ B, x ∉ C := by
        by_contra hh
        apply hfull
        intro x hx
        by_contra hxc
        exact hh ⟨x,hx,hxc⟩
      obtain ⟨x,hxB,hxC⟩ := hex
      have hxA : x ∉ A := fun h => hxC (hAC h)
      have hxM := hnew x hxB hxA
      obtain ⟨p,hpA,hunique,hpd⟩ := hparent x hxB hxA
      have hpC := hAC hpA
      have hpd' : M.card ≤ (neighbors G (g p) ∩ X).card := by
        rw [hkeep p hpA]
        exact hpd
      let U := (C ∩ M).image g
      have hsub : C ∩ M ⊆ M.erase x := by
        intro u hu
        obtain ⟨huC,huM⟩ := Finset.mem_inter.mp hu
        refine Finset.mem_erase.mpr ⟨?_,huM⟩
        intro he
        exact hxC (he ▸ huC)
      have hsmall : U.card < M.card := by
        have h1 : U.card ≤ (C ∩ M).card := Finset.card_image_le
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxM] at h2
        have h3 := Finset.card_pos.mpr ⟨x,hxM⟩
        omega
      obtain ⟨z,hz,hzfree⟩ := free_neighbor (neighbors G (g p) ∩ X) U
        (lt_of_lt_of_le hsmall hpd')
      have hzX := (Finset.mem_inter.mp hz).2
      have hzadj := (mem_neighbors_iff G (g p) z).mp (Finset.mem_inter.mp hz).1
      have hzfresh : ∀ u ∈ C, z ≠ g u := by
        intro u hu he
        have hgu : g u ∈ X := by rw [← he]; exact hzX
        exact hzfree (Finset.mem_image.mpr
          ⟨u,Finset.mem_inter.mpr ⟨hu,hgm u hu hgu⟩,he.symm⟩)
      let g' := Function.update g x z
      have gx : g' x=z := by simp [g']
      have gC : ∀ u ∈ C, g' u=g u := by
        intro u hu
        have hne : u ≠ x := fun he => hxC (he ▸ hu)
        simp [g',Function.update_of_ne hne]
      have hC' : insert x C ⊆ B := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hxB
        · exact hCB hu
      have hlt : B.card-(insert x C).card<n := by
        have hc := Finset.card_le_card hC'
        rw [Finset.card_insert_of_notMem hxC] at hc ⊢
        omega
      apply ih _ hlt (insert x C) g' rfl
        (hAC.trans (Finset.subset_insert _ _)) hC'
      · intro u hu v hv huv
        change u ∈ insert x C at hu
        change v ∈ insert x C at hv
        rcases Finset.mem_insert.mp hu with hux | huC
        · subst u
          rcases Finset.mem_insert.mp hv with hvx | hvC
          · subst v
            rfl
          · exact False.elim (hzfresh v hvC (by simpa only [gx,gC v hvC] using huv))
        · rcases Finset.mem_insert.mp hv with hvx | hvC
          · subst v
            exact False.elim (hzfresh u huC (by simpa only [gx,gC u huC] using huv.symm))
          · exact hgi huC hvC (by simpa only [gC u huC,gC v hvC] using huv)
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hux | huC
        · subst u
          rcases Finset.mem_insert.mp hv with hvx | hvC
          · subst v
            exact False.elim (huv.ne rfl)
          · have he := hunique v (hCB hvC) huv
            subst v
            rw [gx,gC p hpC]
            exact G.symm hzadj
        · rcases Finset.mem_insert.mp hv with hvx | hvC
          · subst v
            have he := hunique u (hCB huC) (T.symm huv)
            subst u
            rw [gC p hpC,gx]
            exact hzadj
          · rw [gC u huC,gC v hvC]
            exact hge u huC v hvC huv
      · intro u hu
        exact (gC u (hAC hu)).trans (hkeep u hu)
      · intro u hu hux
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hxM
        · rw [gC u hu] at hux
          exact hgm u hu hux
      · intro u hu hn
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [gx]
          exact hzX
        · rw [gC u hu]
          exact hadded u hu hn
  exact go _ A f rfl (Finset.Subset.refl A) hAB hinj hedges
    (fun _ _ => rfl) hmark (fun _ hu hn => False.elim (hn hu))

/-- The remaining original leaves may have parents restored in the first
phase. This is required by the second screening test in Section 4. -/
theorem contains_of_relative_leaf_block {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A B M : Finset W) (X : Finset V) (f : W → V)
    (hAB : A ⊆ B)
    (hinj : Set.InjOn f (A : Set W))
    (hedges : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v → G.Adj (f u) (f v))
    (hmark : ∀ u ∈ A, f u ∈ X → u ∈ M)
    (hnew : ∀ x ∈ B, x ∉ A → x ∈ M)
    (hparent : ∀ x ∈ B, x ∉ A → ∃ p ∈ A,
      (∀ y ∈ B, T.Adj x y → y=p) ∧ M.card ≤ cutDegree G X (f p))
    (hrest : ∀ x, x ∉ B → ∃ p ∈ B,
      (∀ y, T.Adj x y → y=p) ∧ (p ∈ A → f p ∈ X))
    (hdeg : ∀ v ∈ X, Fintype.card W ≤ (neighbors G v).card) :
    Contains G T := by
  obtain ⟨g,hgi,hge,hkeep,_,hadded⟩ :=
    extend_relative_leaf_block G T A B M X f hAB hinj hedges hmark hnew hparent
  apply restore_leaves G T B g
  refine ⟨hgi,hge,?_⟩
  intro x hx
  obtain ⟨p,hp,hunique,hpX⟩ := hrest x hx
  refine ⟨p,hp,hunique,hdeg _ ?_⟩
  by_cases hpA : p ∈ A
  · rw [hkeep p hpA]
    exact hpX hpA
  · exact hadded p hp hpA

#print axioms extend_relative_leaf_block
#print axioms contains_of_relative_leaf_block
end Erdos580
