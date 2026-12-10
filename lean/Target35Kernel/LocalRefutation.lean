import Target35Kernel.FragmentedRefutation
import Erdos580.Packed

namespace Erdos580.Refutation

/-- Only clauses actually used by a subtree need to be reduced when
checking that subtree. Inclusion in the original list is a separate proof. -/
theorem noCompletion_of_local_check (C D : Clauses) (target : Nat)
    (S P : Finset Nat) (cert : Cert) (hsub : D ⊆ C)
    (hcheck : check D target S P cert = true) : NoCompletion C target S P := by
  intro X hs hp ht ha
  exact noCompletion_of_check D target S P cert hcheck X hs hp ht
    (fun f hf => ha f (hsub hf))

theorem local_subset_cons {f : Clause} {D C : Clauses}
    (hf : f ∈ C) (hd : D ⊆ C) : f :: D ⊆ C := by
  intro g hg
  rcases List.mem_cons.mp hg with he | he
  · subst g
    exact hf
  · exact hd he

theorem local_subset_nil (C : Clauses) : ([] : Clauses) ⊆ C := by
  intro f hf
  simp at hf

theorem row_mem_of_index {α : Type} (xs : List α) (i : Nat) (x : α)
    (h : xs[i]? = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero =>
      have he : a = x := by simpa using h
      subst x
      simp
    | succ i =>
      exact List.mem_cons.mpr (Or.inr (ih i (by simpa using h)))

/-- A single indexed lookup establishes a reusable membership theorem. -/
theorem numeric_clause_mem (rows : List (List Nat)) (i : Nat) (r : List Nat)
    (h : rows[i]? = some r) : (r.drop 1).toFinset ∈ (numericSets rows).toList := by
  rw [numericSets, List.toList_toArray]
  exact List.mem_map.mpr ⟨r, row_mem_of_index rows i r h, rfl⟩

#print axioms noCompletion_of_local_check
#print axioms local_subset_cons
#print axioms local_subset_nil
#print axioms row_mem_of_index
#print axioms numeric_clause_mem

end Erdos580.Refutation
