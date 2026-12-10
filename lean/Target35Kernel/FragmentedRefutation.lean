import Erdos580.Checker
namespace Erdos580.Refutation

/-- A semantic summary of a subtree, independent of the original certificate
syntax. The same hypotheses as Refutation.sound are retained. -/
def NoCompletion (C : Clauses) (target : Nat) (S P : Finset Nat) : Prop :=
  ∀ X : Finset Nat, S ⊆ X → X ⊆ S ∪ P →
    target ≤ X.card → Avoid C X → False

theorem noCompletion_of_check (C : Clauses) (target : Nat)
    (S P : Finset Nat) (cert : Cert)
    (h : check C target S P cert = true) : NoCompletion C target S P := by
  intro X hs hp ht ha
  exact sound C target cert S P X (check_sound C target cert S P h) hs hp ht ha

theorem noCompletion_drop (C : Clauses) (target : Nat)
    (S P : Finset Nat) (v : Nat) (f : Clause)
    (hf : f ∈ C) (hsub : f ⊆ insert v S)
    (hn : NoCompletion C target S (P.erase v)) :
    NoCompletion C target S P := by
  intro X hS hP ht ha
  have hnot : v ∉ X := by
    intro hx
    apply ha f hf
    intro z hz
    rcases Finset.mem_insert.mp (hsub hz) with rfl | hz
    · exact hx
    · exact hS hz
  apply hn X hS _ ht ha
  intro z hz
  rcases Finset.mem_union.mp (hP hz) with hzS | hzP
  · exact Finset.mem_union_left _ hzS
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by
      intro he; subst z; exact hnot hz, hzP⟩)

theorem noCompletion_split (C : Clauses) (target : Nat)
    (S P : Finset Nat) (v : Nat)
    (hy : NoCompletion C target (insert v S) (P.erase v))
    (hn : NoCompletion C target S (P.erase v)) :
    NoCompletion C target S P := by
  intro X hS hP ht ha
  by_cases h : v ∈ X
  · have hnew : insert v S ⊆ X := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact h
      · exact hS hz
    apply hy X hnew _ ht ha
    intro z hz
    by_cases he : z = v
    · subst z
      simp
    · rcases Finset.mem_union.mp (hP hz) with hzS | hzP
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzS)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he,hzP⟩)
  · apply hn X hS _ ht ha
    intro z hz
    rcases Finset.mem_union.mp (hP hz) with hzS | hzP
    · exact Finset.mem_union_left _ hzS
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by
        intro he; subst z; exact h hz, hzP⟩)

theorem noCompletion_root (C : Clauses) (target : Nat) (U X : Finset Nat)
    (h : NoCompletion C target ∅ U) (hX : X ⊆ U)
    (ht : target ≤ X.card) (ha : Avoid C X) : False :=
  h X (Finset.empty_subset X) (by simpa using hX) ht ha

#print axioms noCompletion_of_check
#print axioms noCompletion_drop
#print axioms noCompletion_split
#print axioms noCompletion_root

/-- A deliberately small split pilot: both branches contradict target 2. -/
theorem noCompletion_pilot :
    NoCompletion [] 2 ∅ ({1} : Finset Nat) := by
  apply noCompletion_split [] 2 ∅ ({1} : Finset Nat) 1
  · exact noCompletion_of_check [] 2 _ _ (.bound []) (by decide +kernel)
  · exact noCompletion_of_check [] 2 _ _ (.bound []) (by decide +kernel)
#print axioms noCompletion_pilot
end Erdos580.Refutation
