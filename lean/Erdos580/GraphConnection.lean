import Erdos580.Packed
import Erdos580.Basic
namespace Erdos580.GraphConnection
open Erdos580.Refutation

/-- Edge labels agree with lexicographic enumeration of the 78 unordered pairs. -/
def edgeCode (u v : Fin 13) : Nat :=
  let a := min u.val v.val
  let b := max u.val v.val
  a * (25-a) / 2 + (b-a)

def pattern (p : Nat) (edges : List (Nat × Nat)) : SimpleGraph (Fin p) where
  Adj u v := u ≠ v ∧ ((u.val,v.val) ∈ edges ∨ (v.val,u.val) ∈ edges)
  symm := by
    intro u v h
    exact ⟨Ne.symm h.1, h.2.symm⟩
  loopless := ⟨fun v h => h.1 rfl⟩

instance patternDecidable (p : Nat) (edges : List (Nat × Nat)) :
    DecidableRel (pattern p edges).Adj := fun u v => by
  change Decidable (u ≠ v ∧ ((u.val,v.val) ∈ edges ∨ (v.val,u.val) ∈ edges))
  infer_instance

def cycleEdges (p : Nat) : List (Nat × Nat) :=
  (List.range p).map (fun i => (i,(i+1)%p))

def imageOf (xs : List Nat) (i : Fin p) : Fin 13 :=
  ⟨(xs[i.val]?.getD 0)%13, Nat.mod_lt _ (by decide)⟩

/-- Verify an actual injective embedding into the edge set fixed ∪ clause. -/
def checkMap (p : Nat) (edges : List (Nat × Nat)) (fixed cl : Finset Nat)
    (xs : List Nat) : Bool :=
  decide (∀ u v : Fin p, imageOf xs u = imageOf xs v → u = v) &&
  decide (∀ u v : Fin p, (pattern p edges).Adj u v →
    edgeCode (imageOf xs u) (imageOf xs v) ∈ fixed ∪ cl)

def Supports (G : SimpleGraph (Fin 13)) (fixed X : Finset Nat) : Prop :=
  ∀ u v : Fin 13, u ≠ v → edgeCode u v ∈ fixed ∪ X → G.Adj u v

theorem map_sound (G : SimpleGraph (Fin 13)) (p : Nat)
    (edges : List (Nat × Nat)) (fixed cl X : Finset Nat) (xs : List Nat)
    (h : checkMap p edges fixed cl xs = true)
    (hs : Supports G fixed X) (hsub : cl ⊆ X) :
    Contains G (pattern p edges) := by
  simp only [checkMap, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hinj, he⟩ := h
  refine ⟨imageOf xs, fun a b hab => hinj a b hab, ?_⟩
  intro u v huv
  have hne : imageOf xs u ≠ imageOf xs v := by
    intro heq
    exact huv.1 (hinj u v heq)
  apply hs _ _ hne
  rcases Finset.mem_union.mp (he u v huv) with hfix | hcl
  · exact Finset.mem_union_left _ hfix
  · exact Finset.mem_union_right _ (hsub hcl)

def checkWitness (core : List (Nat × Nat)) (c : Nat) (fixed cl : Finset Nat) :
    List Nat → Bool
  | 0::xs => checkMap 9 core fixed cl xs
  | 1::xs => decide (c < xs.length ∧ 3 ≤ xs.length) &&
      checkMap xs.length (cycleEdges xs.length) fixed cl xs
  | _ => false

def Absent (G : SimpleGraph (Fin 13)) (core : List (Nat × Nat)) (c : Nat) : Prop :=
  ¬ Contains G (pattern 9 core) ∧
    ∀ p : Nat, c < p → 3 ≤ p → ¬ Contains G (pattern p (cycleEdges p))

theorem witness_sound (G : SimpleGraph (Fin 13)) (core : List (Nat × Nat))
    (c : Nat) (fixed cl X : Finset Nat) (row : List Nat)
    (h : checkWitness core c fixed cl row = true)
    (hs : Supports G fixed X) (ha : Absent G core c) : ¬ cl ⊆ X := by
  intro hsub
  cases row with
  | nil => simp [checkWitness] at h
  | cons tag xs =>
    cases tag with
    | zero =>
      exact ha.1 (map_sound G 9 core fixed cl X xs h hs hsub)
    | succ tag =>
      cases tag with
      | zero =>
        simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ha.2 xs.length h.1.1 h.1.2
          (map_sound G xs.length (cycleEdges xs.length) fixed cl X xs h.2 hs hsub)
      | succ tag => simp [checkWitness] at h

def checkRows (core : List (Nat × Nat)) (c : Nat) (fixed : Finset Nat) :
    List Clause → List (List Nat) → Bool
  | [], [] => true
  | cl::cs, row::rows => checkWitness core c fixed cl row && checkRows core c fixed cs rows
  | _, _ => false

/-- Every clause is backed by an independently checked graph witness. -/
theorem rows_avoid (G : SimpleGraph (Fin 13)) (core : List (Nat × Nat))
    (c : Nat) (fixed X : Finset Nat) (cs : Clauses) (rows : List (List Nat))
    (h : checkRows core c fixed cs rows = true)
    (hs : Supports G fixed X) (ha : Absent G core c) : Avoid cs X := by
  induction cs generalizing rows with
  | nil =>
    intro cl hc
    simp at hc
  | cons cl cs ih =>
    cases rows with
    | nil => simp [checkRows] at h
    | cons row rows =>
      simp only [checkRows, Bool.and_eq_true] at h
      intro f hf
      rcases List.mem_cons.mp hf with he | he
      · subst f
        exact witness_sound G core c fixed cl X row h.1 hs ha
      · exact ih rows h.2 f he

#print axioms map_sound
#print axioms witness_sound
#print axioms rows_avoid
end Erdos580.GraphConnection
