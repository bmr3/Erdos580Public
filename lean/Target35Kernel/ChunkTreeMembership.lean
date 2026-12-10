import Target35Kernel.LocalTreeCoverage
namespace Erdos580.Target35Kernel
open Erdos580 Erdos580.GraphConnection

/-- Lift membership in a literal chunk without reducing the other chunks. -/
theorem level_member_append_left (n : Nat) (xs ys : TreeLevel)
    (G : SimpleGraph (Fin n)) (h : G ∈ levelGraphs n xs) :
    G ∈ levelGraphs n (xs ++ ys) := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  have hb : i.val < (xs ++ ys).size := by
    rw [Array.size_append]
    exact lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  apply List.mem_ofFn.mpr
  refine ⟨⟨i.val,hb⟩,?_⟩
  change pattern n (xs ++ ys)[i.val] = G
  rw [Array.getElem_append_left i.isLt]
  exact hi

theorem level_member_append_right (n : Nat) (xs ys : TreeLevel)
    (G : SimpleGraph (Fin n)) (h : G ∈ levelGraphs n ys) :
    G ∈ levelGraphs n (xs ++ ys) := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  have hb : xs.size+i.val < (xs ++ ys).size := by
    rw [Array.size_append]
    exact Nat.add_lt_add_left i.isLt _
  apply List.mem_ofFn.mpr
  refine ⟨⟨xs.size+i.val,hb⟩,?_⟩
  change pattern n (xs ++ ys)[xs.size+i.val] = G
  rw [Array.getElem_append_right (Nat.le_add_right _ _)]
  simpa only [Nat.add_sub_cancel_left] using hi

#print axioms level_member_append_left
#print axioms level_member_append_right
end Erdos580.Target35Kernel
