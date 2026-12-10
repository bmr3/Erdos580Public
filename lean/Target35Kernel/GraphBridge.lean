import Erdos580.LeafExtension
import Erdos580.EdgeCounts
import Erdos580.Refutation
import Erdos580.TreeReduction

namespace Erdos580.Target35Kernel
open Erdos580
open scoped BigOperators

/-- The remaining normalized even-order obligations, for the literal
vertex statement and arbitrary target trees. -/
def NormalizedEvenOrders35 : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ 17 → NormalizedStatement k

theorem target35_of_normalized (h : NormalizedEvenOrders35) :
    ∀ n : Nat, 1 ≤ n → n ≤ 35 → Statement n := by
  intro n hn hlo
  by_cases h1 : n = 1
  · subst n
    exact statement_one
  have hk1 : 1 ≤ n/2 := by omega
  have hk2 : n/2 ≤ 17 := by omega
  have hh := even_of_normalized (n/2) (by omega) (h (n/2) hk1 hk2)
  by_cases he : n % 2 = 0
  · have heq : n = 2*(n/2) := by omega
    exact heq ▸ hh
  · have heq : n = 2*(n/2)+1 := by omega
    exact heq ▸ odd_of_even (n/2) hh

/-- The exact cut-degree identity with the sum on the exterior side,
which is the quantity used by the new profile certificates. -/
theorem normalized_exterior_degree_sum (G : SimpleGraph (Fin 34))
    (L : Finset (Fin 34))
    (hL : L.card = 17)
    (hdeg : ∀ x ∈ L, (neighbors G x).card = 17)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y) :
    2 * edgeCount (G.induce (L : Set (Fin 34))) +
      (∑ x ∈ Lᶜ, cutDegree G L x) = 289 := by
  have hh := (normalized_edge_counts G L 17 hL hdeg hind).1
  rw [cutSum_symm G L Lᶜ] at hh
  exact hh

#print axioms Erdos580.normalize_counterexample
#print axioms Erdos580.even_of_normalized
#print axioms Erdos580.odd_of_even
#print axioms Erdos580.normalized_edge_counts
#print axioms Erdos580.restore_leaves
#print axioms Erdos580.Refutation.sound
#print axioms target35_of_normalized
#print axioms normalized_exterior_degree_sum

end Erdos580.Target35Kernel
