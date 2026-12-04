import Erdos580.TreeCover
import Erdos580.GraphConnection

namespace Erdos580
open GraphConnection

abbrev TreeLevel := Array (List (Nat × Nat))
abbrev AttachmentRows := Array (Nat × Array Nat)

/-- Data-driven representative lists; each row is an ordinary graph. -/
def levelGraphs (n : Nat) (xs : TreeLevel) : List (SimpleGraph (Fin n)) :=
  List.ofFn (fun i : Fin xs.size => pattern n xs[i.val])

instance attachmentAdjDecidable {n : Nat} (edges : List (Nat × Nat)) (p : Fin n) :
    DecidableRel (attachLeaf (pattern n edges) p).Adj := by
  intro u v
  change Decidable ((attachLeafOption (pattern n edges) p).Adj
    (finSuccEquiv' (Fin.last n) u) (finSuccEquiv' (Fin.last n) v))
  cases (finSuccEquiv' (Fin.last n) u) <;>
    cases (finSuccEquiv' (Fin.last n) v) <;>
    simp only [attachLeafOption] <;> infer_instance

def isoImage (n : Nat) (row : Array Nat) (u : Fin (n+1)) : Fin (n+1) :=
  ⟨(row[u.val]?.getD 0) % (n+1), Nat.mod_lt _ (by omega)⟩

/-- A witness is checked for bijectivity and BOTH directions of adjacency.
Modulo indexing is harmless: the actual resulting finite map is checked. -/
def attachmentIsoOK (n : Nat) (src dst : List (Nat × Nat))
    (p : Fin n) (row : Array Nat) : Prop :=
  (∀ u v : Fin (n+1), isoImage n row u=isoImage n row v → u=v) ∧
  (∀ u v : Fin (n+1), (attachLeaf (pattern n src) p).Adj u v ↔
    (pattern (n+1) dst).Adj (isoImage n row u) (isoImage n row v))

instance attachmentIsoOKDecidable (n : Nat) (src dst : List (Nat × Nat))
    (p : Fin n) (row : Array Nat) : Decidable (attachmentIsoOK n src dst p row) := by
  unfold attachmentIsoOK
  infer_instance

theorem attachmentIso_sound (n : Nat) (src dst : List (Nat × Nat))
    (p : Fin n) (row : Array Nat) (h : attachmentIsoOK n src dst p row) :
    Nonempty (attachLeaf (pattern n src) p ≃g pattern (n+1) dst) := by
  classical
  have hi : Function.Injective (isoImage n row) := fun u v huv => h.1 u v huv
  let e := Equiv.ofBijective (isoImage n row)
    ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  exact ⟨{ toEquiv := e, map_rel_iff' := fun {u v} => (h.2 u v).symm }⟩

def attachmentRowOK (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows)
    (i : Fin xs.size) (p : Fin n) : Prop :=
  let row := rows[i.val*n+p.val]?.getD (0,#[])
  if h : row.1 < ys.size then attachmentIsoOK n xs[i.val] ys[row.1] p row.2 else False

instance attachmentRowOKDecidable (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows)
    (i : Fin xs.size) (p : Fin n) : Decidable (attachmentRowOK n xs ys rows i p) := by
  unfold attachmentRowOK
  dsimp only
  split <;> infer_instance

def levelClosureOK (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows) : Prop :=
  rows.size = xs.size*n ∧
    ∀ (i : Fin xs.size) (p : Fin n), attachmentRowOK n xs ys rows i p

instance levelClosureOKDecidable (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows) :
    Decidable (levelClosureOK n xs ys rows) := by
  unfold levelClosureOK
  infer_instance

/-- Checked concrete rows prove the entire local closure condition. -/
theorem levelClosure_sound (n : Nat) (xs ys : TreeLevel) (rows : AttachmentRows)
    (h : levelClosureOK n xs ys rows) :
    ∀ Q ∈ levelGraphs n xs, ∀ p : Fin n,
      ∃ R ∈ levelGraphs (n+1) ys, Nonempty (attachLeaf Q p ≃g R) := by
  intro Q hQ p
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hQ
  change pattern n xs[i.val] = Q at hi
  subst Q
  have hr := h.2 i p
  let row := rows[i.val*n+p.val]?.getD (0,#[])
  change (if hj : row.1 < ys.size then
    attachmentIsoOK n xs[i.val] ys[row.1] p row.2 else False) at hr
  by_cases hj : row.1 < ys.size
  · rw [dif_pos hj] at hr
    have hiso := hr
    let j : Fin ys.size := ⟨row.1,hj⟩
    refine ⟨pattern (n+1) ys[j.val],?_,?_⟩
    · apply List.mem_ofFn.mpr
      exact ⟨j,rfl⟩
    · exact attachmentIso_sound n xs[i.val] ys[j.val] p row.2 hiso
  · rw [dif_neg hj] at hr
    exact False.elim hr

/-- Base level contains the only graph on one vertex. -/
theorem oneVertexCover (xs : TreeLevel) (hxs : xs = #[[]]) :
    ∀ T : SimpleGraph (Fin 1), T.IsTree →
      ∃ Q ∈ levelGraphs 1 xs, Nonempty (T ≃g Q) := by
  subst xs
  intro T _
  have he : T = pattern 1 [] := by
    ext u v
    have h : u=v := Subsingleton.elim _ _
    subst v
    simp
  refine ⟨pattern 1 [],?_,?_⟩
  · apply List.mem_ofFn.mpr
    exact ⟨⟨0,by decide⟩,rfl⟩
  · rw [he]
    exact ⟨{ toEquiv := Equiv.refl (Fin 1), map_rel_iff' := by intro u v; rfl }⟩

#print axioms attachmentIso_sound
#print axioms levelClosure_sound
#print axioms oneVertexCover
end Erdos580
