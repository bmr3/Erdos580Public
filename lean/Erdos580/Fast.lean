import Erdos580.Packed
import Std.Data.HashSet.Lemmas
namespace Erdos580.Refutation

def clauseKey (f : Clause) : List Nat := Finset.sort (· ≤ ·) f

theorem clauseKey_injective : Function.Injective clauseKey := by
  intro a b h
  have h' := congrArg List.toFinset h
  simpa [clauseKey, Finset.sort_toFinset] using h'

theorem indexed_mem (C : Clauses) (f : Clause) :
    (Std.HashSet.ofList (C.map clauseKey)).contains (clauseKey f) =
      decide (f ∈ C) := by
  rw [Std.HashSet.contains_ofList]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := List.mem_map.mp h
    exact (clauseKey_injective he) ▸ hg
  · intro h
    exact List.mem_map.mpr ⟨f, h, rfl⟩

def checkWith (memC : Clause → Bool) (target : Nat) (S P : Finset Nat) : Cert → Bool
  | .conflict f => memC f && decide (f ⊆ S)
  | .bound gs => decide (S.card + gs.length < target) &&
      decide (∀ x ∈ P, ∃ g ∈ gs.toFinset, x ∈ g) &&
      decide (∀ g ∈ gs.toFinset, ∀ x ∈ g, ∀ y ∈ g,
        x ≠ y → memC ({x,y} : Finset Nat) = true)
  | .drop v f next => decide (v ∈ P) && memC f &&
      decide (f ⊆ insert v S) && checkWith memC target S (P.erase v) next
  | .split v yes no => decide (v ∈ P) &&
      checkWith memC target (insert v S) (P.erase v) yes &&
      checkWith memC target S (P.erase v) no

theorem checkWith_eq (C : Clauses) (memC : Clause → Bool)
    (hm : ∀ f, memC f = decide (f ∈ C))
    (target : Nat) (cert : Cert) (S P : Finset Nat) :
    checkWith memC target S P cert = check C target S P cert := by
  induction cert generalizing S P with
  | conflict f => simp [checkWith, check, hm]
  | bound gs => simp [checkWith, check, hm]
  | drop v f next ih => simp [checkWith, check, hm, ih]
  | split v yes no ihY ihN => simp [checkWith, check, ihY, ihN]

def checkedPackedFast (cs gs : Array (Finset Nat)) (U : Finset Nat)
    (target : Nat) (program : List String) : Bool :=
  let index := Std.HashSet.ofList (cs.toList.map clauseKey)
  match decodePacked cs gs program with
  | some cert => checkWith (fun f => index.contains (clauseKey f)) target ∅ U cert
  | none => false

theorem checkedPackedFast_eq (cs gs : Array (Finset Nat)) (U : Finset Nat)
    (target : Nat) (program : List String) :
    checkedPackedFast cs gs U target program = checkedPacked cs gs U target program := by
  cases hd : decodePacked cs gs program with
  | none => simp [checkedPackedFast, checkedPacked, hd]
  | some cert =>
    simp only [checkedPackedFast, checkedPacked, hd]
    exact checkWith_eq cs.toList _ (indexed_mem cs.toList) target cert ∅ U

theorem packed_fast_unsat (cs gs : Array (Finset Nat)) (U : Finset Nat)
    (target : Nat) (program : List String)
    (h : checkedPackedFast cs gs U target program = true)
    (X : Finset Nat) (hX : X ⊆ U) (hsize : target ≤ X.card)
    (havoid : Avoid cs.toList X) : False := by
  rw [checkedPackedFast_eq] at h
  exact packed_unsat cs gs U target program h X hX hsize havoid

#print axioms checkedPackedFast_eq
#print axioms packed_fast_unsat
end Erdos580.Refutation
