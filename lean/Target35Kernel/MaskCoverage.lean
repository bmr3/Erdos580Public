import Target35Kernel.Foundations

namespace Erdos580.Target35Kernel

/-- A certified reference bound is a property of the actual host,
not of the Python generator or its claimed representative. -/
def GoodRef17 (A : List (Fin 17)) : Prop :=
  ∀ (V : Type) (H : HamiltonHost17 V) (s t : V) (q : Fin 17 → Bool),
    s ≠ t → (∀ a, H.lab a ≠ s) → (∀ a, H.lab a ≠ t) →
    (∀ a ∈ A, H.adj s (H.lab a)) →
    (∀ a, q a = true → H.adj t (H.lab a)) →
    ((List.finRange 17).filter q).length + A.length ≤ 15

theorem goodRef_of_checked_cover (A : List (Fin 17))
    (groups : List (List (Fin 17))) (rules : List ShiftedRule17)
    (h : checkCover17 A groups rules = true)
    (hsize : A.length + groups.length ≤ 15) : GoodRef17 A := by
  intro V H s t q hst hs ht hA hq
  have hh := checked_cover17_sound H s t A groups rules q h hst hs ht hA hq
  omega

def dihedral17 (z : Fin 17) (flip : Bool) (a : Fin 17) : Fin 17 :=
  rotate17 z (if flip then reflect17 a else a)

def inverseDihedral17 (z : Fin 17) (flip : Bool) (a : Fin 17) : Fin 17 :=
  if flip then reflect17 (unrotate17 z a) else unrotate17 z a

theorem reflect17_involutive (a : Fin 17) : reflect17 (reflect17 a) = a := by
  apply Fin.ext
  change 16 - (16 - a.val) = a.val
  omega

theorem dihedral17_inverse (z : Fin 17) (flip : Bool) (a : Fin 17) :
    dihedral17 z flip (inverseDihedral17 z flip a) = a := by
  cases flip <;> simp [dihedral17, inverseDihedral17, reflect17_involutive, rotate17_inverse]

theorem dihedral17_checked (z : Fin 17) (flip : Bool) :
    checkCycleMap cycle17 (dihedral17 z flip) = true := by
  cases flip
  · exact rotate17_checked z
  · exact checkedCycleMap_comp cycle17 (rotate17 z) reflect17
      (rotate17_checked z) reflect17_checked

def relabelHost17 {V : Type} (H : HamiltonHost17 V) (p : Fin 17 → Fin 17)
    (hp : checkCycleMap cycle17 p = true) : HamiltonHost17 V where
  adj := H.adj
  lab a := H.lab (p a)
  neighbors a := H.neighbors (p a)
  symm := H.symm
  injective a b he := (checkCycleMap_sound cycle17 p hp).1 a b (H.injective _ _ he)
  cycle a b he := H.cycle _ _ ((checkCycleMap_sound cycle17 p hp).2 a b he)
  degree a := H.degree (p a)
  neighbor a v hv := H.neighbor (p a) v hv
  avoid := H.avoid

theorem relabel_count_le17 (p inv : Fin 17 → Fin 17)
    (hi : ∀ a, p (inv a) = a) (q : Fin 17 → Bool) :
    ((List.finRange 17).filter q).length ≤
      ((List.finRange 17).filter (fun a => q (p a))).length := by
  let xs := (List.finRange 17).filter q
  let ys := (List.finRange 17).filter (fun a => q (p a))
  have hn : xs.Nodup := filter_nodup_plain q (List.finRange 17) (by decide +kernel)
  have hsub : xs ⊆ ys.map p := by
    intro a ha
    have hq := (List.mem_filter.mp ha).2
    refine List.mem_map.mpr ⟨inv a, ?_, hi a⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, ?_⟩
    change q (p (inv a)) = true
    rw [hi]
    exact hq
  have hh := distinct_subset_length xs (ys.map p) hn hsub
  simpa [xs, ys] using hh

/-- The representative need not be identical to the actual mask:
a checked image contained in it, with sufficient length, suffices. -/
def checkOrbitRef17 (A R : List (Fin 17)) (z : Fin 17) (flip : Bool) : Bool :=
  decide (A.length ≤ R.length) &&
  R.all (fun a => decide (dihedral17 z flip a ∈ A))

theorem goodRef_of_orbit (A R : List (Fin 17)) (z : Fin 17) (flip : Bool)
    (hR : GoodRef17 R) (hcheck : checkOrbitRef17 A R z flip = true) :
    GoodRef17 A := by
  intro V H s t q hst hs ht hA hq
  let p := dihedral17 z flip
  have hh := andTrueParts _ _ hcheck
  have hlen : A.length ≤ R.length := of_decide_eq_true hh.1
  have hsub : ∀ a ∈ R, H.adj s (H.lab (p a)) := by
    intro a ha
    exact hA _ (of_decide_eq_true (List.all_eq_true.mp hh.2 a ha))
  have hb := hR V (relabelHost17 H p (dihedral17_checked z flip)) s t
    (fun a => q (p a)) hst (fun a => hs _) (fun a => ht _) hsub
    (fun a ha => hq _ ha)
  have hc := relabel_count_le17 p (inverseDihedral17 z flip)
    (dihedral17_inverse z flip) q
  omega

/-- Soundness of a row in the exhaustive orbit table. Out-of-range
representative indices are rejected for every relevant degree. -/
abbrev OrbitRow17 := Nat × Fin 17 × Bool

def checkOrbitRow17 (reps : Array (List (Fin 17))) (A : List (Fin 17))
    (row : OrbitRow17) : Bool :=
  if A.length < 8 || 11 < A.length then true
  else match reps[row.1]? with
    | none => false
    | some R => checkOrbitRef17 A R row.2.1 row.2.2

theorem orbit_row_sound17 (reps : Array (List (Fin 17))) (A : List (Fin 17))
    (row : OrbitRow17) (hrep : ∀ (i : Nat) (R : List (Fin 17)), reps[i]? = some R → GoodRef17 R)
    (h : checkOrbitRow17 reps A row = true) (hl : 8 ≤ A.length)
    (hu : A.length ≤ 11) : GoodRef17 A := by
  have hlow : ¬ A.length < 8 := by omega
  have hhigh : ¬ 11 < A.length := by omega
  cases he : reps[row.1]? with
  | none => simp [checkOrbitRow17, hlow, hhigh, he] at h
  | some R =>
    have hc : checkOrbitRef17 A R row.2.1 row.2.2 = true := by
      simpa [checkOrbitRow17, hlow, hhigh, he] using h
    exact goodRef_of_orbit A R row.2.1 row.2.2 (hrep _ R he) hc

/-- Check one finite list of masks, with an exactly matching row list. -/
def checkOrbitRows17 (reps : Array (List (Fin 17))) :
    List (List (Fin 17)) → List OrbitRow17 → Bool
  | [], [] => true
  | A::as, r::rs => checkOrbitRow17 reps A r && checkOrbitRows17 reps as rs
  | _, _ => false

theorem orbit_rows_sound17 (reps : Array (List (Fin 17)))
    (masks : List (List (Fin 17))) (rows : List OrbitRow17)
    (hrep : ∀ (i : Nat) (R : List (Fin 17)), reps[i]? = some R → GoodRef17 R)
    (h : checkOrbitRows17 reps masks rows = true) :
    ∀ A ∈ masks, 8 ≤ A.length → A.length ≤ 11 → GoodRef17 A := by
  induction masks generalizing rows with
  | nil => simp
  | cons A as ih =>
    cases rows with
    | nil => simp [checkOrbitRows17] at h
    | cons r rs =>
      have hh := andTrueParts _ _ h
      intro B hB hl hu
      rcases List.mem_cons.mp hB with he | he
      · subst B
        exact orbit_row_sound17 reps A r hrep hh.1 hl hu
      · exact ih rs hh.2 B he hl hu

/-- No assumed count of orbits: cover every filtered neighborhood
through the Cartesian product of two explicitly exhaustive sublists. -/
theorem all_low_refs_of_blocks17 (reps : Array (List (Fin 17)))
    (left right : List (Fin 17))
    (hsplit : left ++ right = List.finRange 17)
    (hrep : ∀ (i : Nat) (R : List (Fin 17)), reps[i]? = some R → GoodRef17 R)
    (hblocks : ∀ P ∈ maskSubsets left, ∃ rows,
      checkOrbitRows17 reps ((maskSubsets right).map (fun Q => P ++ Q)) rows = true) :
    ∀ p : Fin 17 → Bool, 8 ≤ ((List.finRange 17).filter p).length →
      ((List.finRange 17).filter p).length ≤ 11 →
      GoodRef17 ((List.finRange 17).filter p) := by
  intro p hl hu
  let P := left.filter p
  let Q := right.filter p
  obtain ⟨rows, hr⟩ := hblocks P (filter_mem_maskSubsets p left)
  have hmem : P ++ Q ∈ (maskSubsets right).map (fun Q => P ++ Q) :=
    List.mem_map.mpr ⟨Q, filter_mem_maskSubsets p right, rfl⟩
  have he : P ++ Q = (List.finRange 17).filter p := by
    rw [← hsplit, List.filter_append]
  rw [← he] at hl hu ⊢
  exact orbit_rows_sound17 reps _ rows hrep hr _ hmem hl hu

theorem orbit_row_reject_bad_index :
    checkOrbitRow17 #[] ([0,1,2,3,4,5,6,7] : List (Fin 17)) (0,0,false) = false := by
  decide +kernel

theorem orbit_row_accept_identity :
    checkOrbitRow17 #[[0,1,2,3,4,5,6,7]] [0,1,2,3,4,5,6,7] (0,0,false) = true := by
  decide +kernel

#print axioms goodRef_of_checked_cover
#print axioms reflect17_involutive
#print axioms dihedral17_inverse
#print axioms dihedral17_checked
#print axioms relabel_count_le17
#print axioms goodRef_of_orbit
#print axioms orbit_row_sound17
#print axioms orbit_rows_sound17
#print axioms all_low_refs_of_blocks17
#print axioms orbit_row_reject_bad_index
#print axioms orbit_row_accept_identity


/-- The entire Hamiltonian density range follows from the universal low
reference bounds. There are no unaccounted maximum-degree cases. -/
theorem real13970_all_reference_exclusion {V : Type}
    (hlow : ∀ p : Fin 17 → Bool, 8 ≤ ((List.finRange 17).filter p).length →
      ((List.finRange 17).filter p).length ≤ 11 →
      GoodRef17 ((List.finRange 17).filter p))
    (H : HamiltonHost17 V) (s : V) (ts : List V)
    (p : Fin 17 → Bool) (q : V → Fin 17 → Bool) (m : Nat)
    (hm : m ≤ 84)
    (hs : ∀ a, H.lab a ≠ s)
    (hst : ∀ t ∈ ts, s ≠ t) (ht : ∀ t ∈ ts, ∀ a, H.lab a ≠ t)
    (hp : ∀ a, p a = true → H.adj s (H.lab a))
    (hq : ∀ t ∈ ts, ∀ a, q t a = true → H.adj t (H.lab a))
    (hmax : ∀ t ∈ ts, ((List.finRange 17).filter (q t)).length ≤
      ((List.finRange 17).filter p).length)
    (hlen : ts.length = 16)
    (htotal : 2*m + ((List.finRange 17).filter p).length +
      (ts.map (fun t => ((List.finRange 17).filter (q t)).length)).sum = 289) :
    False := by
  let A := (List.finRange 17).filter p
  let ds := ts.map (fun t => ((List.finRange 17).filter (q t)).length)
  by_cases hh : 12 ≤ A.length
  · exact real13970_reference12_density_exclusion H s ts p q m hm hs hst ht
      hh hp hq hlen htotal
  have hu : A.length ≤ 11 := by omega
  have hl : ds.length = 16 := by simpa [ds] using hlen
  have hmax' : ∀ x ∈ ds, x ≤ A.length := by
    intro x hx
    obtain ⟨t, hmem, he⟩ := List.mem_map.mp hx
    rw [← he]
    exact hmax t hmem
  have hsum := sum_le_length_mul ds A.length hmax'
  rw [hl] at hsum
  change 2*m + A.length + ds.sum = 289 at htotal
  have hd : 8 ≤ A.length := by omega
  have hgood : GoodRef17 A := hlow p hd hu
  have hb : ∀ x ∈ ds, x ≤ 15-A.length := by
    intro x hx
    obtain ⟨t, hmem, he⟩ := List.mem_map.mp hx
    have hbound := hgood V H s t (q t) (hst t hmem) hs (ht t hmem)
      (fun a ha => hp a (List.mem_filter.mp ha).2) (hq t hmem)
    omega
  have hsum' := sum_le_length_mul ds (15-A.length) hb
  rw [hl] at hsum'
  omega

#print axioms real13970_all_reference_exclusion

end Erdos580.Target35Kernel
