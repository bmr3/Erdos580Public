import Erdos580.TreeWitness
import Mathlib.Tactic

namespace Erdos580.Target35Kernel
open Erdos580 Erdos580.GraphConnection

/-- A literal graph is in the global inventory only after checking its
actual indexed entry. This lookup is separate from isomorphism checking. -/
theorem level_member_of_lookup (n : Nat) (xs : TreeLevel)
    (i : Fin xs.size) (es : List (Nat × Nat)) (h : xs[i.val] = es) :
    pattern n es ∈ levelGraphs n xs := by
  apply List.mem_ofFn.mpr
  refine ⟨i, ?_⟩
  change pattern n xs[i.val] = pattern n es
  rw [h]

def SourceCoverage (n : Nat) (xs ys : TreeLevel) (i : Fin xs.size) : Prop :=
  ∀ p : Fin n, ∃ R ∈ levelGraphs (n+1) ys,
    Nonempty (attachLeaf (pattern n xs[i.val]) p ≃g R)

theorem source_coverage_of_literal (n : Nat) (xs ys : TreeLevel)
    (i : Fin xs.size) (src : List (Nat × Nat)) (he : xs[i.val] = src)
    (h : ∀ p : Fin n, ∃ R ∈ levelGraphs (n+1) ys,
      Nonempty (attachLeaf (pattern n src) p ≃g R)) :
    SourceCoverage n xs ys i := by
  intro p
  rw [he]
  exact h p

/-- No global array of attachment maps is required. The source inventory
is still covered universally and the target membership is proved. -/
theorem source_coverage_complete (n : Nat) (xs ys : TreeLevel)
    (h : ∀ i : Fin xs.size, SourceCoverage n xs ys i) :
    ∀ Q ∈ levelGraphs n xs, ∀ p : Fin n,
      ∃ R ∈ levelGraphs (n+1) ys, Nonempty (attachLeaf Q p ≃g R) := by
  intro Q hQ p
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hQ
  change pattern n xs[i.val] = Q at hi
  subst Q
  exact h i p

#print axioms level_member_of_lookup
#print axioms source_coverage_of_literal
#print axioms source_coverage_complete
end Erdos580.Target35Kernel
