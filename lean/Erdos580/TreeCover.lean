import Erdos580.TreeReduction

namespace Erdos580

/-- Adjoin a single leaf, indexed by none, to the parent p. -/
def attachLeafOption {n : Nat} (Q : SimpleGraph (Fin n)) (p : Fin n) :
    SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some j => j=p
    | some i, none => i=p
    | some i, some j => Q.Adj i j
  symm := by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact Q.symm h
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some i =>
      change Q.Adj i i at h
      exact h.ne rfl⟩

/-- Give the new leaf the last label. -/
def attachLeaf {n : Nat} (Q : SimpleGraph (Fin n)) (p : Fin n) :
    SimpleGraph (Fin (n+1)) :=
  (attachLeafOption Q p).comap (finSuccEquiv' (Fin.last n))

/-- Every nontrivial tree is an attachment to a smaller tree, up to
isomorphism. This bridges actual SimpleGraph trees to finite generation. -/
theorem tree_is_leaf_attachment {n : Nat} (hn : 0<n)
    (T : SimpleGraph (Fin (n+1))) (ht : T.IsTree) :
    ∃ (Q : SimpleGraph (Fin n)) (p : Fin n), Q.IsTree ∧
      Nonempty (T ≃g attachLeaf Q p) := by
  classical
  letI : Nontrivial (Fin (n+1)) := ⟨⟨⟨0,by omega⟩,⟨n,by omega⟩,
    fun he => by have h := congrArg Fin.val he; simp at h; omega⟩⟩
  obtain ⟨v,w,hvw,hu,hF⟩ := tree_remove_leaf T ht
  let F := T.induce ({v}ᶜ : Set (Fin (n+1)))
  let e : Fin n ≃ ({v}ᶜ : Set (Fin (n+1))) := finSuccAboveEquiv v
  let Q := F.comap e
  let p : Fin n := e.symm ⟨w, hvw.ne.symm⟩
  have hp : v.succAbove p = w := by
    have h := e.apply_symm_apply ⟨w,hvw.ne.symm⟩
    exact congrArg Subtype.val h
  have hQ : Q.IsTree := (SimpleGraph.Iso.comap e F).isTree_iff.mpr hF
  have hleaf (j : Fin n) : T.Adj v (v.succAbove j) ↔ j=p := by
    constructor
    · intro h
      have he := hu _ h
      apply e.injective
      apply Subtype.ext
      change v.succAbove j = v.succAbove p
      exact he.trans hp.symm
    · rintro rfl
      rw [hp]
      exact hvw
  let f : attachLeafOption Q p ≃g T :=
    { toEquiv := (finSuccEquiv' v).symm
      map_rel_iff' := by
        intro x y
        cases x with
        | none =>
          cases y with
          | none =>
            change T.Adj v v ↔ False
            exact iff_false_intro (fun h => h.ne rfl)
          | some j =>
            change T.Adj v (v.succAbove j) ↔ j=p
            exact hleaf j
        | some i =>
          cases y with
          | none =>
            change T.Adj (v.succAbove i) v ↔ i=p
            exact ⟨fun h => (hleaf i).mp (T.symm h),
              fun h => T.symm ((hleaf i).mpr h)⟩
          | some j => rfl }
  let g : attachLeaf Q p ≃g T :=
    (SimpleGraph.Iso.comap (finSuccEquiv' (Fin.last n))
      (attachLeafOption Q p)).trans f
  exact ⟨Q,p,hQ,⟨g.symm⟩⟩

/-- Isomorphic smaller trees give isomorphic leaf attachments when the
chosen parents correspond. -/
theorem attachLeaf_iso {n : Nat} {Q R : SimpleGraph (Fin n)}
    (e : Q ≃g R) (p : Fin n) :
    Nonempty (attachLeaf Q p ≃g attachLeaf R (e p)) := by
  let f : attachLeafOption Q p ≃g attachLeafOption R (e p) :=
    { toEquiv := Equiv.optionCongr e.toEquiv
      map_rel_iff' := by
        intro x y
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some j =>
            change e j=e p ↔ j=p
            exact e.injective.eq_iff
        | some i =>
          cases y with
          | none =>
            change e i=e p ↔ i=p
            exact e.injective.eq_iff
          | some j =>
            change R.Adj (e i) (e j) ↔ Q.Adj i j
            exact e.map_rel_iff }
  let g := SimpleGraph.Iso.comap (finSuccEquiv' (Fin.last n))
    (attachLeafOption Q p)
  let h := SimpleGraph.Iso.comap (finSuccEquiv' (Fin.last n))
    (attachLeafOption R (e p))
  exact ⟨(g.trans f).trans h.symm⟩

/-- A representative family covers every tree at a given order. -/
def TreeCover (reps : (n : Nat) → List (SimpleGraph (Fin n))) (n : Nat) : Prop :=
  ∀ T : SimpleGraph (Fin n), T.IsTree →
    ∃ Q ∈ reps n, Nonempty (T ≃g Q)

/-- A finite local closure certificate suffices for exhaustive coverage.
It is unnecessary to trust an external nonisomorphic-tree generator:
check the order-one representative and every leaf attachment of each
previous representative. No injectivity or uniqueness of the list is
required. -/
theorem treeCover_of_leaf_closure
    (reps : (n : Nat) → List (SimpleGraph (Fin n))) (K : Nat)
    (hbase : TreeCover reps 1)
    (hstep : ∀ n, 0<n → n<K → ∀ Q ∈ reps n, ∀ p : Fin n,
      ∃ R ∈ reps (n+1), Nonempty (attachLeaf Q p ≃g R)) :
    ∀ n, 0<n → n≤K → TreeCover reps n := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn hK
    by_cases hn0 : n=0
    · subst n
      exact hbase
    intro T ht
    have hn' : 0<n := by omega
    obtain ⟨Q,p,hQ,⟨e⟩⟩ := tree_is_leaf_attachment hn' T ht
    obtain ⟨R,hR,⟨f⟩⟩ := ih hn' (by omega) Q hQ
    obtain ⟨g⟩ := attachLeaf_iso f p
    obtain ⟨S,hS,⟨h⟩⟩ := hstep n hn' (by omega) R hR (f p)
    exact ⟨S,hS,⟨(e.trans g).trans h⟩⟩

#print axioms tree_is_leaf_attachment
#print axioms attachLeaf_iso
#print axioms treeCover_of_leaf_closure
end Erdos580
