import GeneratedBlock3.AssemblyAll
import Erdos580.Extremal548

#print Erdos580.Statement
#print Erdos580.Target27
#print Erdos580.high
#print Erdos580.neighbors
#print Erdos580.Contains

-- Independently state the finite problem using explicit adjacency
-- filters and Mathlib's own non-induced containment predicate.
noncomputable def LiteralVertex580Through27 : Prop := by
  classical
  exact ∀ n : Nat, 1 ≤ n → n ≤ 27 →
    ∀ G : SimpleGraph (Fin n),
      (n+1)/2 ≤ (Finset.univ.filter (fun v : Fin n =>
        (n+1)/2 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card)).card →
      ∀ t : Nat, 1 ≤ t → t ≤ n/2 →
        ∀ T : SimpleGraph (Fin t), T.IsTree → T.IsContained G

theorem literal_vertex580_through27 : LiteralVertex580Through27 := by
  classical
  intro n hn h27 G hG t ht htn T hT
  apply (Erdos580.contains_iff_isContained T G).mp
  apply Erdos580.target27 n hn h27 G _ t ht htn T hT
  simpa only [Erdos580.high, Erdos580.neighbors] using hG

#check Erdos580.target27
#print axioms Erdos548.tree_free_edge_bound
#print axioms Erdos580.target27
#print axioms literal_vertex580_through27
