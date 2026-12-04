import Erdos580.Basic

namespace Erdos580

/-- Removing a leaf from a nontrivial tree leaves a tree, and the leaf
has a unique parent. This is the mathematical starting point of a
complete inductive enumeration, not an assumption about NetworkX. -/
theorem tree_remove_leaf {V : Type*} [Fintype V] [Nontrivial V]
    (T : SimpleGraph V) (ht : T.IsTree) :
    ∃ v p : V, T.Adj v p ∧
      (∀ w, T.Adj v w → w=p) ∧ (T.induce ({v}ᶜ : Set V)).IsTree := by
  classical
  obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨p,hp,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  refine ⟨v,p,hp,hu,?_⟩
  exact ⟨ht.isConnected.induce_compl_singleton_of_degree_eq_one hv,
    ht.IsAcyclic.induce _⟩

/-- Graph containment is invariant under relabeling the target. -/
theorem contains_of_target_iso {V W U : Type*} (G : SimpleGraph V)
    (T : SimpleGraph W) (Q : SimpleGraph U) (e : T ≃g Q)
    (h : Contains G Q) : Contains G T := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨fun x => f (e x), hf.comp e.injective,?_⟩
  intro x y hxy
  exact ha (e.toHom.map_adj hxy)

/-- The finite type after leaf removal has precisely one fewer vertex. -/
theorem leaf_complement_card {V : Type*} [Fintype V] (v : V) :
    Nat.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  let A : Finset V := Finset.univ.erase v
  have hA : (A : Set V) = ({v}ᶜ : Set V) := by
    ext w
    simp [A]
  have hc : A.card + 1 = Fintype.card V := by
    have h := Finset.card_erase_of_mem (Finset.mem_univ v)
    simp only [Finset.card_univ] at h
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    change (Finset.univ.erase v).card + 1 = Fintype.card V
    omega
  rw [← hA]
  simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hc

#print axioms tree_remove_leaf
#print axioms contains_of_target_iso
#print axioms leaf_complement_card
end Erdos580
