import Erdos580.PathCoreSplit
import Erdos580.LongPathFinish

namespace Erdos580
open GraphConnection Screening

/-- Label the two parts of an arbitrary partition, rather than assume
a particular labeling of the extremal host. -/
theorem label_partition_8_5 {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (hn : Fintype.card V = 13)
    (hc : C.card = 8) (hd : Cᶜ.card = 5) :
    ∃ e : Fin 13 ≃ V, ∀ i, (e i ∈ C ↔ i.val < 8) := by
  classical
  let l : Fin 8 ≃ (C : Set V) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hc)).symm
  let r : Fin 5 ≃ ((Cᶜ : Finset V) : Set V) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe Cᶜ).trans hd)).symm
  let f : Fin 13 → V := fun i =>
    if h : i.val < 8 then (l ⟨i.val,h⟩).val
    else (r ⟨i.val-8,by have hi := i.isLt; omega⟩).val
  have hmem : ∀ i, f i ∈ C ↔ i.val < 8 := by
    intro i
    by_cases h : i.val < 8
    · constructor
      · intro _
        exact h
      · intro _
        simp only [f,dif_pos h]
        exact (l ⟨i.val,h⟩).property
    · have hnot : f i ∉ C := by
        simp only [f,dif_neg h]
        exact Finset.mem_compl.mp (r ⟨i.val-8,by have hi := i.isLt; omega⟩).property
      exact iff_of_false hnot h
  have hi : Function.Injective f := by
    intro i j he
    have hm : i.val < 8 ↔ j.val < 8 := by
      rw [← hmem i,← hmem j,he]
    by_cases h : i.val < 8
    · have hj := hm.mp h
      have h' : (l ⟨i.val,h⟩).val = (l ⟨j.val,hj⟩).val := by
        simpa only [f,dif_pos h,dif_pos hj] using he
      exact Fin.ext (congrArg (fun u : Fin 8 => u.val) (l.injective (Subtype.ext h')))
    · have hj : ¬ j.val < 8 := fun hj => h (hm.mpr hj)
      have h' : (r ⟨i.val-8,by have hi := i.isLt; omega⟩).val =
          (r ⟨j.val-8,by have hj' := j.isLt; omega⟩).val := by
        simpa only [f,dif_neg h,dif_neg hj] using he
      have hv := congrArg (fun u : Fin 5 => u.val) (r.injective (Subtype.ext h'))
      apply Fin.ext
      change i.val-8 = j.val-8 at hv
      omega
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by simp [hn]⟩
  exact ⟨Equiv.ofBijective f hb,hmem⟩

/-- Explicit ordering of the entire nine-vertex core along a path. -/
def FullPathCoreOK (es : Edges) (r : SplitCoreRow) (p : Fin 13 → Fin 9) : Prop :=
  LeafCore (pattern 13 es) (insert r.v r.A) ∧
  (∀ u ∈ insert r.v r.A, ∀ w ∈ insert r.v r.A, p u = p w → u = w) ∧
  (∀ u ∈ insert r.v r.A, ∀ w ∈ insert r.v r.A, (pattern 13 es).Adj u w →
    (p u).val+1 = (p w).val ∨ (p w).val+1 = (p u).val)

set_option synthInstance.maxSize 4096 in
instance fullPathCoreOKDecidable (es : Edges) (r : SplitCoreRow) (p : Fin 13 → Fin 9) :
    Decidable (FullPathCoreOK es r p) := by
  letI : DecidableRel (pattern 13 es).Adj := patternDecidable 13 es
  unfold FullPathCoreOK LeafCore
  infer_instance

theorem fullPathCoreOK_sound (es : Edges) (r : SplitCoreRow) (p : Fin 13 → Fin 9)
    (hr : FullPathCoreOK es r p) (G : SimpleGraph (Fin 26))
    (L : Finset (Fin 26)) (z : Fin 9 → (L : Set (Fin 26)))
    (hz : PathSequence (G.induce (L : Set (Fin 26))) z)
    (hdeg : ∀ x ∈ L, 13 ≤ (neighbors G x).card) :
    Contains G (pattern 13 es) := by
  classical
  obtain ⟨hcore,hinj,hedges⟩ := hr
  let f : Fin 13 → Fin 26 := fun u => (z (p u)).val
  apply restore_leaves G (pattern 13 es) (insert r.v r.A) f
  constructor
  · intro u hu w hw h
    exact hinj u hu w hw (hz.1 (Subtype.ext h))
  · intro u hu w hw h
    rcases hedges u hu w hw h with he | he
    · exact hz.2 _ _ he
    · exact G.symm (hz.2 _ _ he)
  · intro x hx
    obtain ⟨v,hv,hadj⟩ := hcore x hx
    refine ⟨v,hv,hadj,?_⟩
    rw [Fintype.card_fin]
    exact hdeg _ (z (p v)).property

def Dense13Alternative {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) : Prop :=
    (∃ p : Fin 9 → V, PathSequence H p) ∨
    ∃ C : Finset V, C.card = 8 ∧ Cᶜ.card = 5 ∧
      (∀ x ∈ C, ∀ y ∉ C, ¬ H.Adj x y) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y) ∧
      (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, x ≠ y → H.Adj x y) ∧
      edgeCount H = 38

/-- Both branches of the dense-13 dichotomy imply actual target containment. -/
theorem path_core_of_dichotomy (es : Edges) (r : SplitCoreRow)
    (p : Fin 13 → Fin 9) (hsplit : SplitCoreOK es r) (hpath : FullPathCoreOK es r p)
    (G : SimpleGraph (Fin 26)) (hL : (high G 13).card = 13)
    (hcase : Dense13Alternative (G.induce (high G 13 : Set (Fin 26)))) :
    Contains G (pattern 13 es) := by
  classical
  let L := high G 13
  let K := G.induce (L : Set (Fin 26))
  have hdeg : ∀ x ∈ L, 13 ≤ (neighbors G x).card :=
    fun x hx => (mem_high_iff G 13 x).mp hx
  have hS : Lᶜ.card = 13 := by
    rw [Finset.card_compl,Fintype.card_fin]
    change 26-L.card = 13
    have hcard : L.card = 13 := hL
    omega
  rcases hcase with ⟨z,hz⟩ | ⟨C,hc,hd,hcut,hleft,hright,_⟩
  · exact fullPathCoreOK_sound es r p hpath G L z hz hdeg
  · have hn : Fintype.card (L : Set (Fin 26)) = 13 := (Fintype.card_coe L).trans hL
    obtain ⟨e,he⟩ := label_partition_8_5 C hn hc hd
    apply splitCoreOK_sound es r hsplit G L e hS hdeg
    · intro u v huv hsame
      have hne : e u ≠ e v := fun h => huv (e.injective h)
      by_cases hu : u.val < 8
      · exact hleft _ ((he u).mpr hu) _ ((he v).mpr (hsame.mp hu)) hne
      · have hnu : e u ∉ C := fun h => hu ((he u).mp h)
        have hnv : e v ∉ C := fun h => hu (hsame.mpr ((he v).mp h))
        exact hright _ (Finset.mem_compl.mpr hnu) _ (Finset.mem_compl.mpr hnv) hne
    · intro u v hu hv
      exact hcut _ ((he u).mpr hu) _ (fun h => by have hh := (he v).mp h; omega)

#print axioms label_partition_8_5
#print axioms fullPathCoreOK_sound
#print axioms path_core_of_dichotomy
end Erdos580
