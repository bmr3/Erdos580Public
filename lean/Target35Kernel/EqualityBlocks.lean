import Erdos580.EqualityLayoutCheck

namespace Erdos580.Target35Kernel
open Erdos580.Equality

def checkLayoutBlock {n : Nat} (hn : 0 < n) (xs : Array Edges)
    (rs : Array (EqualityLayout n)) (start count : Nat) : Bool :=
  (List.range count).all fun j =>
    if hi : start+j < xs.size then
      if hr : start+j < rs.size then
        decide (LayoutOK hn xs[start+j] rs[start+j])
      else false
    else false

theorem layout_block_sound {n : Nat} (hn : 0 < n) (xs : Array Edges)
    (rs : Array (EqualityLayout n)) (start count j : Nat)
    (hj : j < count) (hi : start+j < xs.size) (hr : start+j < rs.size)
    (h : checkLayoutBlock hn xs rs start count = true) :
    LayoutOK hn xs[start+j] rs[start+j] := by
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have hp : decide (LayoutOK hn xs[start+j] rs[start+j]) = true := by
    simpa [hi, hr] using hh
  exact of_decide_eq_true hp

/-- All rows must belong to a checked interval. This derives the same
LayoutTableOK proposition as the original monolithic checker. -/
theorem layout_table_of_blocks {n : Nat} (hn : 0 < n)
    (xs : Array Edges) (rs : Array (EqualityLayout n))
    (chunk : Nat) (hc : 0 < chunk) (hs : rs.size = xs.size)
    (hblocks : ∀ b : Nat, b*chunk < xs.size →
      checkLayoutBlock hn xs rs (b*chunk) (min chunk (xs.size-b*chunk)) = true) :
    LayoutTableOK hn xs rs := by
  refine ⟨hs, ?_⟩
  intro i
  have hiR : i.val < rs.size := by rw [hs]; exact i.isLt
  rw [dif_pos hiR]
  let b := i.val / chunk
  let j := i.val % chunk
  have he : b*chunk+j = i.val := by
    simpa [b,j,Nat.mul_comm] using Nat.div_add_mod i.val chunk
  have hlt := i.isLt
  have hb : b*chunk < xs.size := by omega
  have hi : b*chunk+j < xs.size := by omega
  have hr : b*chunk+j < rs.size := by omega
  have hj1 : j < chunk := Nat.mod_lt _ hc
  have hj2 : j < xs.size-b*chunk := by omega
  have hj : j < min chunk (xs.size-b*chunk) := lt_min hj1 hj2
  have hh := layout_block_sound hn xs rs (b*chunk)
    (min chunk (xs.size-b*chunk)) j hj hi hr (hblocks b hb)
  simpa only [he] using hh

#print axioms layout_block_sound
#print axioms layout_table_of_blocks
end Erdos580.Target35Kernel
