import Erdos580.Refutation
namespace Erdos580.Refutation

def check (C : Clauses) (target : Nat) (S P : Finset Nat) : Cert → Bool
  | .conflict f => decide (f ∈ C) && decide (f ⊆ S)
  | .bound gs => decide (S.card + gs.length < target) &&
      decide (∀ x ∈ P, ∃ g ∈ gs.toFinset, x ∈ g) &&
      decide (∀ g ∈ gs.toFinset, ∀ x ∈ g, ∀ y ∈ g,
        x ≠ y → ({x,y} : Finset Nat) ∈ C)
  | .drop v f next => decide (v ∈ P) && decide (f ∈ C) &&
      decide (f ⊆ insert v S) && check C target S (P.erase v) next
  | .split v yes no => decide (v ∈ P) &&
      check C target (insert v S) (P.erase v) yes &&
      check C target S (P.erase v) no

theorem check_sound (C : Clauses) (target : Nat) (cert : Cert)
    (S P : Finset Nat) (h : check C target S P cert = true) :
    Valid C target S P cert := by
  induction cert generalizing S P with
  | conflict f => simpa [check, Valid] using h
  | bound gs =>
    simpa [check, Valid, and_assoc] using h
  | drop v f next ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨hv,hf,hs,hn⟩ := h
    exact ⟨hv,hf,hs,ih S (P.erase v) hn⟩
  | split v yes no ihY ihN =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨hv,hy,hn⟩ := h
    exact ⟨hv,ihY (insert v S) (P.erase v) hy,ihN S (P.erase v) hn⟩

theorem checked_unsat (C : Clauses) (U : Finset Nat) (target : Nat) (cert : Cert)
    (h : check C target ∅ U cert = true) :
    ∀ X : Finset Nat, X ⊆ U → target ≤ X.card → Avoid C X → False := by
  intro X hx ht ha
  apply sound C target cert ∅ U X (check_sound C target cert ∅ U h)
  · exact Finset.empty_subset X
  · simpa using hx
  · exact ht
  · exact ha
end Erdos580.Refutation
