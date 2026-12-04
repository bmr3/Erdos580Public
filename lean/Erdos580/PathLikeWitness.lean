import Erdos580.PathLike
import Erdos580.Screening
import Erdos580.GraphConnection

namespace Erdos580.Screening
open GraphConnection

/-- Exactly the structural shortcut used by the arithmetic classifier. -/
def pathLikeShape (k : Nat) (es : Edges) : Bool := Id.run do
  let vs := List.range k
  let leaves := vs.filter (fun v => deg es vs v == 1)
  let branch := vs.filter (fun v => decide (2 < deg es vs v))
  if branch.isEmpty then return true
  if branch.length == 1 then
    return decide (leaves.length-2 ≤
      (leaves.filter (fun v => adjacent es v branch.head!)).length)
  return false

structure PathRow (k : Nat) where
  A : Finset (Fin k)
  p : Fin k
  d : Nat
  indices : Array Nat

def PathRow.idx {k : Nat} (r : PathRow k) (u : Fin k) : Nat :=
  r.indices[u.val]?.getD 0

/-- Check the actual path body and every omitted leaf. The numerical
pathLikeShape flag alone is never used as a structural proof. -/
def PathRowOK {k : Nat} (es : Edges) (r : PathRow k) : Prop :=
  r.d ≤ k ∧ r.p ∈ r.A ∧
  (∀ x ∈ r.A, r.idx x < r.d) ∧
  (∀ u ∈ r.A, ∀ v ∈ r.A, r.idx u = r.idx v → u = v) ∧
  (∀ u ∈ r.A, ∀ v ∈ r.A, (pattern k es).Adj u v →
    r.idx u+1=r.idx v ∨ r.idx v+1=r.idx u) ∧
  (∀ x, x ∉ r.A → ∀ y, (pattern k es).Adj x y → y=r.p)

set_option synthInstance.maxSize 4096 in
instance pathRowOKDecidable {k : Nat} (es : Edges) (r : PathRow k) :
    Decidable (PathRowOK es r) := by
  letI : DecidableRel (pattern k es).Adj := patternDecidable k es
  unfold PathRowOK
  infer_instance

theorem pathSequence_prefix {V : Type*} (G : SimpleGraph V) {d n : Nat}
    (h : d ≤ n) (z : Fin n → V) (hz : PathSequence G z) :
    PathSequence G (z ∘ Fin.castLE h) := by
  refine ⟨hz.1.comp (Fin.castLE_injective h),?_⟩
  intro i j hij
  exact hz.2 (Fin.castLE h i) (Fin.castLE h j) hij

theorem pathRow_sound {k : Nat} (es : Edges) (r : PathRow k)
    (h : PathRowOK es r)
    (G : SimpleGraph (Fin (2*k)))
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (z : Fin (k+1) → Fin (2*k)) (hz : PathSequence G z) :
    Contains G (pattern k es) := by
  obtain ⟨hd,hp,hidx,hi,he,hl⟩ := h
  have hlayout : PathStarLayout (pattern k es) r.A r.p r.d r.idx := by
    refine ⟨hp,hidx,?_,he,hl⟩
    intro u hu v hv huv
    exact hi u hu v hv huv
  have hsize : r.d+1 ≤ k+1 := by omega
  exact normalized_pathStar_of_path G (pattern k es) hind
    r.A r.p r.d r.idx hlayout _ (pathSequence_prefix G hsize z hz)

def PathShapeOK {k : Nat} (es : Edges) : Option (PathRow k) → Prop
  | none => pathLikeShape k es = false
  | some r => PathRowOK es r

instance pathShapeOKDecidable {k : Nat} (es : Edges)
    (r : Option (PathRow k)) : Decidable (PathShapeOK es r) := by
  cases r <;> unfold PathShapeOK <;> infer_instance

/-- For any checked representative, the structural exception is
discharged from a single long host path. -/
theorem pathShape_sound {k : Nat} (es : Edges) (r : Option (PathRow k))
    (h : PathShapeOK es r) (hshape : pathLikeShape k es = true)
    (G : SimpleGraph (Fin (2*k)))
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (z : Fin (k+1) → Fin (2*k)) (hz : PathSequence G z) :
    Contains G (pattern k es) := by
  cases r with
  | none =>
    change pathLikeShape k es = false at h
    rw [h] at hshape
    contradiction
  | some r => exact pathRow_sound es r h G hind z hz

/-- Two high vertices belong to the same connected component in a
host of order 2k. Each closed neighborhood contains at least k+1
vertices, so the two reachable sets intersect. -/
theorem high_reachable_normalized {k : Nat}
    (G : SimpleGraph (Fin (2*k))) (u v : Fin (2*k))
    (hu : u ∈ high G k) (hv : v ∈ high G k) :
    G.Reachable u v := by
  classical
  let U := insert u (neighbors G u)
  let V := insert v (neighbors G v)
  have huN : u ∉ neighbors G u := by
    intro h
    exact ((mem_neighbors_iff G u u).mp h).ne rfl
  have hvN : v ∉ neighbors G v := by
    intro h
    exact ((mem_neighbors_iff G v v).mp h).ne rfl
  have hcU : k+1 ≤ U.card := by
    change k+1 ≤ (insert u (neighbors G u)).card
    rw [Finset.card_insert_of_notMem huN]
    have h := (mem_high_iff G k u).mp hu
    omega
  have hcV : k+1 ≤ V.card := by
    change k+1 ≤ (insert v (neighbors G v)).card
    rw [Finset.card_insert_of_notMem hvN]
    have h := (mem_high_iff G k v).mp hv
    omega
  obtain ⟨w,hwU,hwV⟩ := common_neighbor U V Finset.univ
    (Finset.subset_univ _) (Finset.subset_univ _) (by
      rw [Finset.card_univ,Fintype.card_fin]
      omega)
  have huw : G.Reachable u w := by
    rcases Finset.mem_insert.mp hwU with h | h
    · subst w
      exact SimpleGraph.Reachable.refl u
    · exact ((mem_neighbors_iff G u w).mp h).reachable
  have hvw : G.Reachable v w := by
    rcases Finset.mem_insert.mp hwV with h | h
    · subst w
      exact SimpleGraph.Reachable.refl v
    · exact ((mem_neighbors_iff G v w).mp h).reachable
  exact huw.trans hvw.symm

#print axioms pathSequence_prefix
#print axioms pathRow_sound
#print axioms pathShape_sound
#print axioms high_reachable_normalized
end Erdos580.Screening
