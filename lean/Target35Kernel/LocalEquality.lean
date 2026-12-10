import Erdos580.EqualityLayoutCheck

namespace Erdos580.Target35Kernel
open Erdos580.Equality

/-- Join locally checked tables without reevaluating their layout predicates. -/
theorem layout_table_append {n : Nat} (hn : 0 < n)
    (xs ys : Array Edges) (rs ss : Array (EqualityLayout n))
    (hx : LayoutTableOK hn xs rs) (hy : LayoutTableOK hn ys ss) :
    LayoutTableOK hn (xs ++ ys) (rs ++ ss) := by
  have hsz : (rs ++ ss).size = (xs ++ ys).size := by
    simp only [Array.size_append, hx.1, hy.1]
  refine ⟨hsz, ?_⟩
  intro i
  have hiR : i.val < (rs ++ ss).size := by rw [hsz]; exact i.isLt
  rw [dif_pos hiR]
  by_cases hl : i.val < xs.size
  · have hr : i.val < rs.size := by rw [hx.1]; exact hl
    have hh := hx.2 (⟨i.val, hl⟩ : Fin xs.size)
    rw [dif_pos hr] at hh
    rw [Array.getElem_append_left hl, Array.getElem_append_left hr]
    exact hh
  · have hle : xs.size ≤ i.val := Nat.le_of_not_gt hl
    have hleR : rs.size ≤ i.val := by rw [hx.1]; exact hle
    have hit := i.isLt
    simp only [Array.size_append] at hit
    have hj : i.val-xs.size < ys.size := by omega
    have hjR : i.val-xs.size < ss.size := by rw [hy.1]; exact hj
    have hh := hy.2 (⟨i.val-xs.size, hj⟩ : Fin ys.size)
    rw [dif_pos hjR] at hh
    rw [Array.getElem_append_right hle, Array.getElem_append_right hleR]
    simpa only [hx.1] using hh

#print axioms layout_table_append
end Erdos580.Target35Kernel
