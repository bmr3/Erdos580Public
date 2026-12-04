import Erdos580.LeafExtension
import Erdos580.BipartitePeeling

namespace Erdos580

/-- Restore a designated block of leaves into X. Only marked target vertices
can occupy X; the degree budget is the number of marked vertices, rather
than the order of the whole tree. All original images are preserved. -/
theorem extend_marked_leaf_block {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A B M : Finset W) (X : Finset V) (f : W → V)
    (hAB : A ⊆ B)
    (hinj : Set.InjOn f (A : Set W))
    (hedges : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v → G.Adj (f u) (f v))
    (hmark : ∀ u ∈ A, f u ∈ X → u ∈ M)
    (hnew : ∀ x ∈ B, x ∉ A → x ∈ M)
    (hparent : ∀ x ∈ B, x ∉ A → ∃ p ∈ A,
      (∀ y, T.Adj x y → y=p) ∧ M.card ≤ cutDegree G X (f p)) :
    ∃ g : W → V, Set.InjOn g (B : Set W) ∧
      (∀ u ∈ B, ∀ v ∈ B, T.Adj u v → G.Adj (g u) (g v)) ∧
      (∀ u ∈ A, g u=f u) ∧
      (∀ u ∈ B, g u ∈ X → u ∈ M) := by
  classical
  have go : ∀ n : Nat, ∀ (C : Finset W) (g : W → V),
      B.card-C.card=n → A ⊆ C → C ⊆ B →
      Set.InjOn g (C : Set W) →
      (∀ u ∈ C, ∀ v ∈ C, T.Adj u v → G.Adj (g u) (g v)) →
      (∀ u ∈ A, g u=f u) →
      (∀ u ∈ C, g u ∈ X → u ∈ M) →
      ∃ g' : W → V, Set.InjOn g' (B : Set W) ∧
        (∀ u ∈ B, ∀ v ∈ B, T.Adj u v → G.Adj (g' u) (g' v)) ∧
        (∀ u ∈ A, g' u=f u) ∧
        (∀ u ∈ B, g' u ∈ X → u ∈ M) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C g hn hAC hCB hgi hge hkeep hgm
      by_cases hfull : B ⊆ C
      · have he : B=C := Finset.Subset.antisymm hfull hCB
        subst C
        exact ⟨g,hgi,hge,hkeep,hgm⟩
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
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact False.elim (huv.ne rfl)
          · have he := hunique v huv
            subst v
            rw [gx,gC p hpC]
            exact G.symm hzadj
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · have he := hunique u (T.symm huv)
            subst u
            rw [gC p hpC,gx]
            exact hzadj
          · rw [gC u hu,gC v hv]
            exact hge u hu v hv huv
      · intro u hu
        exact (gC u (hAC hu)).trans (hkeep u hu)
      · intro u hu hux
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hxM
        · rw [gC u hu] at hux
          exact hgm u hu hux
  exact go _ A f rfl (Finset.Subset.refl A) hAB hinj hedges
    (fun _ _ => rfl) hmark

/-- Two-phase leaf restoration used in Sections 3.3 and 4. First restore
the low-parent leaves using a restricted degree budget; then restore
all remaining high-parent leaves using the full vertex degree. -/
theorem contains_of_marked_leaf_block {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A B M : Finset W) (X : Finset V) (f : W → V)
    (hAB : A ⊆ B)
    (hinj : Set.InjOn f (A : Set W))
    (hedges : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v → G.Adj (f u) (f v))
    (hmark : ∀ u ∈ A, f u ∈ X → u ∈ M)
    (hnew : ∀ x ∈ B, x ∉ A → x ∈ M)
    (hparent : ∀ x ∈ B, x ∉ A → ∃ p ∈ A,
      (∀ y, T.Adj x y → y=p) ∧ M.card ≤ cutDegree G X (f p))
    (hrest : ∀ x, x ∉ B → ∃ p ∈ A,
      (∀ y, T.Adj x y → y=p) ∧ Fintype.card W ≤ (neighbors G (f p)).card) :
    Contains G T := by
  obtain ⟨g,hgi,hge,hkeep,_⟩ :=
    extend_marked_leaf_block G T A B M X f hAB hinj hedges hmark hnew hparent
  apply restore_leaves G T B g
  refine ⟨hgi,hge,?_⟩
  intro x hx
  obtain ⟨p,hp,hunique,hd⟩ := hrest x hx
  refine ⟨p,hAB hp,hunique,?_⟩
  rw [hkeep p hp]
  exact hd

#print axioms extend_marked_leaf_block
#print axioms contains_of_marked_leaf_block
end Erdos580
