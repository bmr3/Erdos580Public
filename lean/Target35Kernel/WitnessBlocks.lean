import Erdos580.GraphConnection
import Erdos580.Packed

namespace Erdos580.Target35Kernel
open Erdos580.Refutation Erdos580.GraphConnection

/-- Combining checked witness lists preserves the full original checker. -/
theorem checkRows_append (core : List (Nat × Nat)) (c : Nat)
    (fixed : Finset Nat) (cs ds : List Clause) (rs ss : List (List Nat))
    (hc : checkRows core c fixed cs rs = true)
    (hd : checkRows core c fixed ds ss = true) :
    checkRows core c fixed (cs ++ ds) (rs ++ ss) = true := by
  induction cs generalizing rs with
  | nil =>
    cases rs with
    | nil => simpa using hd
    | cons r rs => simp [checkRows] at hc
  | cons cl cs ih =>
    cases rs with
    | nil => simp [checkRows] at hc
    | cons r rs =>
      simp only [checkRows, Bool.and_eq_true] at hc
      simp only [List.cons_append, checkRows, Bool.and_eq_true]
      exact ⟨hc.1, ih rs hc.2⟩

theorem numericSets_toList_append (a b : List (List Nat)) :
    (numericSets (a ++ b)).toList =
      (numericSets a).toList ++ (numericSets b).toList := by
  simp [numericSets, List.map_append]

#print axioms checkRows_append
#print axioms numericSets_toList_append

/-- Literal row tables can be joined without rechecking any witness. -/
theorem checkRows_numeric_append (core : List (Nat × Nat)) (c : Nat)
    (fixed : Finset Nat) (a b r s : List (List Nat))
    (ha : checkRows core c fixed (numericSets a).toList r = true)
    (hb : checkRows core c fixed (numericSets b).toList s = true) :
    checkRows core c fixed (numericSets (a ++ b)).toList (r ++ s) = true := by
  rw [numericSets_toList_append]
  exact checkRows_append core c fixed _ _ r s ha hb

#print axioms checkRows_numeric_append
end Erdos580.Target35Kernel
