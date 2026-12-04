import Erdos580.LeafExtension

namespace Erdos580

/-- A core is a set from which the original tree can be recovered by adding
    leaves whose parents are already in the core. -/
def LeafCore {W : Type*} [DecidableEq W] (T : SimpleGraph W) (A : Finset W) : Prop :=
  ∀ x, x ∉ A → ∃ p ∈ A, ∀ y, T.Adj x y → y = p

/-- Actual containment of the induced core in the high-degree vertices is
    sufficient for containment of the whole tree. This removes the need to
    manually supply a partial embedding in restore_leaves. -/
theorem contains_of_induced_core {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (L : Finset V) (hcore : LeafCore T A)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hc : Contains (G.induce (L : Set V)) (T.induce (A : Set W))) :
    Contains G T := by
  classical
  obtain ⟨f,hf,ha⟩ := hc
  by_cases hv : Nonempty V
  · let v0 : V := Classical.choice hv
    let g : W → V := fun w => if hw : w ∈ A then (f ⟨w,hw⟩).val else v0
    have hg : ∀ w (hw : w ∈ A), g w = (f ⟨w,hw⟩).val := by
      intro w hw
      simp [g,hw]
    apply restore_leaves G T A g
    constructor
    · intro u hu v hv h
      rw [hg u hu,hg v hv] at h
      exact congrArg Subtype.val (hf (Subtype.ext h))
    · intro u hu v hv huv
      rw [hg u hu,hg v hv]
      exact ha (show (T.induce (A : Set W)).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv)
    · intro x hx
      obtain ⟨p,hp,hunique⟩ := hcore x hx
      refine ⟨p,hp,hunique,?_⟩
      rw [hg p hp]
      exact hdeg _ (f ⟨p,hp⟩).property
  · have hW : IsEmpty W := by
      refine ⟨fun w => ?_⟩
      by_cases hw : w ∈ A
      · exact hv ⟨(f ⟨w,hw⟩).val⟩
      · obtain ⟨p,hp,_⟩ := hcore w hw
        exact hv ⟨(f ⟨p,hp⟩).val⟩
    letI := hW
    refine ⟨fun w => isEmptyElim w, ?_, ?_⟩
    · intro u
      exact isEmptyElim u
    · intro u
      exact isEmptyElim u

theorem induced_core_free {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (L : Finset V) (hcore : LeafCore T A)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hfree : ¬ Contains G T) :
    ¬ Contains (G.induce (L : Set V)) (T.induce (A : Set W)) :=
  fun hc => hfree (contains_of_induced_core G T A L hcore hdeg hc)

/-- Specialize to the high side of a normalized counterexample. -/
theorem high_core_free (k t : Nat) (G : SimpleGraph (Fin (2*k)))
    (T : SimpleGraph (Fin t)) (A : Finset (Fin t)) (ht : t ≤ k)
    (hcore : LeafCore T A) (hfree : ¬ Contains G T) :
    ¬ Contains (G.induce (high G k : Set (Fin (2*k))))
      (T.induce (A : Set (Fin t))) := by
  apply induced_core_free G T A (high G k) hcore ?_ hfree
  intro v hv
  simp only [Fintype.card_fin]
  exact ht.trans ((mem_high_iff G k v).mp hv)

#print axioms contains_of_induced_core
#print axioms high_core_free
end Erdos580
