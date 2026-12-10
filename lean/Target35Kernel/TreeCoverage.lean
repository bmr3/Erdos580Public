import Erdos580.TreeWitness

namespace Erdos580.Target35Kernel

/-- Each block verifies all attachments of a contiguous range of representatives.
No trust is placed in the external enumeration or the proposed isomorphisms. -/
def checkAttachmentBlock (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows)
    (start count : Nat) : Bool :=
  (List.range count).all fun j =>
    if hi : start+j < xs.size then
      (List.finRange n).all fun p => decide (attachmentRowOK n xs ys rows ⟨start+j,hi⟩ p)
    else false

theorem attachment_block_sound (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows)
    (start count j : Nat) (hj : j < count) (hi : start+j < xs.size)
    (p : Fin n) (h : checkAttachmentBlock n xs ys rows start count = true) :
    attachmentRowOK n xs ys rows ⟨start+j,hi⟩ p := by
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have hp : (List.finRange n).all (fun p =>
      decide (attachmentRowOK n xs ys rows ⟨start+j,hi⟩ p)) = true := by
    simpa [hi] using hh
  exact of_decide_eq_true (List.all_eq_true.mp hp p (List.mem_finRange p))

/-- Reassemble a complete level from disjoint contiguous blocks.
The division algorithm guarantees that no representative is omitted. -/
theorem levelClosure_of_blocks (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows)
    (chunk : Nat) (hchunk : 0 < chunk)
    (hsize : rows.size = xs.size*n)
    (hblocks : ∀ b : Nat, b*chunk < xs.size →
      checkAttachmentBlock n xs ys rows (b*chunk) (min chunk (xs.size-b*chunk)) = true) :
    levelClosureOK n xs ys rows := by
  refine ⟨hsize, ?_⟩
  intro i p
  let b := i.val / chunk
  let j := i.val % chunk
  have he : b*chunk+j = i.val := by
    simpa [b,j,Nat.mul_comm] using Nat.div_add_mod i.val chunk
  have hlt := i.isLt
  have hb : b*chunk < xs.size := by omega
  have hi : b*chunk+j < xs.size := by omega
  have hj1 : j < chunk := Nat.mod_lt _ hchunk
  have hj2 : j < xs.size-b*chunk := by omega
  have hj : j < min chunk (xs.size-b*chunk) := lt_min hj1 hj2
  have hh := attachment_block_sound n xs ys rows (b*chunk)
    (min chunk (xs.size-b*chunk)) j hj hi p (hblocks b hb)
  have hfin : (⟨b*chunk+j,hi⟩ : Fin xs.size) = i := Fin.ext he
  rw [hfin] at hh
  exact hh

theorem treeCover_blocked_step (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows)
    (chunk : Nat) (hchunk : 0 < chunk) (hsize : rows.size = xs.size*n)
    (hblocks : ∀ b : Nat, b*chunk < xs.size →
      checkAttachmentBlock n xs ys rows (b*chunk) (min chunk (xs.size-b*chunk)) = true) :
    ∀ Q ∈ levelGraphs n xs, ∀ p : Fin n,
      ∃ R ∈ levelGraphs (n+1) ys, Nonempty (attachLeaf Q p ≃g R) :=
  levelClosure_sound n xs ys rows
    (levelClosure_of_blocks n xs ys rows chunk hchunk hsize hblocks)

#print axioms attachment_block_sound
#print axioms levelClosure_of_blocks
#print axioms treeCover_blocked_step
#print axioms Erdos580.treeCover_of_leaf_closure

end Erdos580.Target35Kernel
