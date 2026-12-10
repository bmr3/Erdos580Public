import Target35Kernel.MaskCoverage

namespace Erdos580.Target35Kernel

/-- A local table carries literal representatives. Its soundness does not
depend on indices into a global array, or on the generator's orbit count. -/
def LocalOrbitRow17 := List (Fin 17) × Fin 17 × Bool

def checkLocalRow17 (A : List (Fin 17)) (r : LocalOrbitRow17) : Bool :=
  if A.length < 8 || 11 < A.length then true
  else checkOrbitRef17 A r.1 r.2.1 r.2.2

def checkLocalRows17 : List (List (Fin 17)) → List LocalOrbitRow17 → Bool
  | [], [] => true
  | A::as, r::rs => checkLocalRow17 A r && checkLocalRows17 as rs
  | _, _ => false

def LocalRowsGood17 : List (List (Fin 17)) → List LocalOrbitRow17 → Prop
  | [], [] => True
  | A::as, r::rs =>
      (8 ≤ A.length → A.length ≤ 11 → GoodRef17 r.1) ∧ LocalRowsGood17 as rs
  | _, _ => False

theorem local_row_sound17 (A : List (Fin 17)) (r : LocalOrbitRow17)
    (h : checkLocalRow17 A r = true)
    (hg : 8 ≤ A.length → A.length ≤ 11 → GoodRef17 r.1)
    (hl : 8 ≤ A.length) (hu : A.length ≤ 11) : GoodRef17 A := by
  have hlow : ¬ A.length < 8 := by omega
  have hhigh : ¬ 11 < A.length := by omega
  have hc : checkOrbitRef17 A r.1 r.2.1 r.2.2 = true := by
    simpa [checkLocalRow17, hlow, hhigh] using h
  exact goodRef_of_orbit A r.1 r.2.1 r.2.2 (hg hl hu) hc

theorem local_rows_sound17 (masks : List (List (Fin 17)))
    (rows : List LocalOrbitRow17)
    (h : checkLocalRows17 masks rows = true)
    (hg : LocalRowsGood17 masks rows) :
    ∀ A ∈ masks, 8 ≤ A.length → A.length ≤ 11 → GoodRef17 A := by
  induction masks generalizing rows with
  | nil => simp
  | cons A as ih =>
    cases rows with
    | nil => simp [checkLocalRows17] at h
    | cons r rs =>
      have hh := andTrueParts _ _ h
      have hg' : (8 ≤ A.length → A.length ≤ 11 → GoodRef17 r.1) ∧
          LocalRowsGood17 as rs := hg
      intro B hB hl hu
      rcases List.mem_cons.mp hB with he | he
      · subst B
        exact local_row_sound17 A r hh.1 hg'.1 hl hu
      · exact ih rs hh.2 hg'.2 B he hl hu

/-- The local rows may be checked independently in a three-way split.
Every actual Boolean neighborhood occurs in one of the blocks. -/
theorem all_low_refs_of_local_blocks17 (left middle right : List (Fin 17))
    (hsplit : left ++ middle ++ right = List.finRange 17)
    (hblocks : ∀ P ∈ maskSubsets left, ∀ Q ∈ maskSubsets middle,
      ∃ rows, checkLocalRows17 ((maskSubsets right).map (fun R => P ++ Q ++ R)) rows = true ∧
        LocalRowsGood17 ((maskSubsets right).map (fun R => P ++ Q ++ R)) rows) :
    ∀ p : Fin 17 → Bool, 8 ≤ ((List.finRange 17).filter p).length →
      ((List.finRange 17).filter p).length ≤ 11 →
      GoodRef17 ((List.finRange 17).filter p) := by
  intro p hl hu
  let P := left.filter p
  let Q := middle.filter p
  let R := right.filter p
  obtain ⟨rows, hc, hg⟩ := hblocks P (filter_mem_maskSubsets p left)
    Q (filter_mem_maskSubsets p middle)
  have hm : P ++ Q ++ R ∈ (maskSubsets right).map (fun S => P ++ Q ++ S) :=
    List.mem_map.mpr ⟨R, filter_mem_maskSubsets p right, rfl⟩
  have he : P ++ Q ++ R = (List.finRange 17).filter p := by
    rw [← hsplit, List.filter_append, List.filter_append]
  rw [← he] at hl hu ⊢
  exact local_rows_sound17 _ rows hc hg _ hm hl hu

theorem local_row_reject_wrong_mask17 :
    checkLocalRow17 [0,1,2,3,4,5,6,7] ([0,1,2,3,4,5,6,8],0,false) = false := by
  decide +kernel

theorem local_rows_reject_missing17 :
    checkLocalRows17 [[0,1,2,3,4,5,6,7]] [] = false := by decide +kernel

#print axioms local_row_sound17
#print axioms local_rows_sound17
#print axioms all_low_refs_of_local_blocks17
#print axioms local_row_reject_wrong_mask17
#print axioms local_rows_reject_missing17

end Erdos580.Target35Kernel
