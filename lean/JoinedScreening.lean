import AssembledScreening

namespace Erdos580.Screening
open GraphConnection

/-- Each batch must agree in size and in its actual labeled target.
No agreement of ordering between independent generators is assumed. -/
def Aligned {α β : Type} (xs : Array (Edges × α)) (ys : Array (Edges × β)) : Prop :=
  xs.size = ys.size ∧ ∀ i : Fin xs.size,
    if h : i.val < ys.size then xs[i.val].1 = ys[i.val].1 else False

instance alignedDecidable {α β : Type} (xs : Array (Edges × α))
    (ys : Array (Edges × β)) : Decidable (Aligned xs ys) := by
  unfold Aligned
  letI (i : Fin xs.size) : Decidable
      (if h : i.val < ys.size then xs[i.val].1 = ys[i.val].1 else False) := by
    split <;> infer_instance
  infer_instance

theorem aligned_property {α β : Type} (xs : Array (Edges × α))
    (ys : Array (Edges × β)) (h : Aligned xs ys)
    (P : Edges → β → Prop) (hc : ∀ j : Fin ys.size, P ys[j.val].1 ys[j.val].2)
    (i : Fin xs.size) : ∃ data : β, P xs[i.val].1 data := by
  have hi : i.val < ys.size := by rw [← h.1]; exact i.isLt
  let j : Fin ys.size := ⟨i.val,hi⟩
  have he := h.2 i
  rw [dif_pos hi] at he
  refine ⟨ys[j.val].2,?_⟩
  rw [he]
  exact hc j

def batchEdges {α : Type} (xs : Array (Edges × α)) : List Edges :=
  List.ofFn (fun i : Fin xs.size => xs[i.val].1)

/-- Semantic classification of a representative, including the actual
possible internal edge count. Unlike an arithmetic table, the host is
an arbitrary normalized graph. The path-like exception is explicit. -/
def ScreenedEdge (k : Nat) (es : Edges) : Prop :=
  ∀ G : SimpleGraph (Fin (2*k)),
    (high G k).card = k →
    (∀ x ∈ high G k, (neighbors G x).card = k) →
    (∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y) →
    (pattern k es).IsTree → ¬ Contains G (pattern k es) →
    let m := edgeCount (G.induce (high G k : Set (Fin (2*k))))
    (∃ c : Option (CoreRow k), m ∈ finalRowCases es c) ∧
    (m ∈ residual 0 k es ∨ pathLike k es = true) ∧
    diameterAtMost5 k es = false

/-- Reuse the actual four checked witness predicates on exactly the
same edges as the checked core row. This is a mathematical implication
for every host; no new numerical search takes place in this proof. -/
theorem screened_batch {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)
    (cores : Array (Edges × Option (CoreRow k)))
    (rel base : Array (Edges × List (RelativeRow k)))
    (one : Array (Edges × List (OneLeafRow k)))
    (exc : Array (Edges × List (ExceptionalRow k)))
    (ar : Aligned cores rel) (ab : Aligned cores base)
    (ao : Aligned cores one) (ae : Aligned cores exc)
    (hc : ∀ i : Fin cores.size, FinalRowOK cores[i.val].1 cores[i.val].2)
    (hr : ∀ i : Fin rel.size, RelativeRowsOK rel[i.val].1 rel[i.val].2)
    (hb : ∀ i : Fin base.size, BasePeelingRowsOK base[i.val].1 base[i.val].2)
    (ho : ∀ i : Fin one.size, OneLeafRowsOK one[i.val].1 one[i.val].2)
    (he : ∀ i : Fin exc.size, ExceptionalRowsOK exc[i.val].1 exc[i.val].2) :
    ∀ es ∈ batchEdges cores, ScreenedEdge k es := by
  intro es hes
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hes
  change cores[i.val].1 = es at hi
  subst es
  obtain ⟨rs,hrs⟩ := aligned_property cores rel ar RelativeRowsOK hr i
  obtain ⟨bs,hbs⟩ := aligned_property cores base ab BasePeelingRowsOK hb i
  obtain ⟨os,hos⟩ := aligned_property cores one ao OneLeafRowsOK ho i
  obtain ⟨xs,hxs⟩ := aligned_property cores exc ae ExceptionalRowsOK he i
  intro G hL hdeg hind hT hfree
  obtain ⟨hm,hres,hd⟩ :=
    finalRow_sound hk h13 cores[i.val].1 cores[i.val].2 (hc i)
      rs bs os xs hrs hbs hos hxs G hL hdeg hind hT hfree
  exact ⟨⟨cores[i.val].2,hm⟩,hres,hd⟩

theorem screened_append {k : Nat} {a b : List Edges}
    (ha : ∀ es ∈ a, ScreenedEdge k es)
    (hb : ∀ es ∈ b, ScreenedEdge k es) :
    ∀ es ∈ a ++ b, ScreenedEdge k es := by
  intro es hes
  rcases List.mem_append.mp hes with h | h
  · exact ha es h
  · exact hb es h

/-- The full finite reduction for an arbitrary tree follows from
the already verified coverage and the checked edge-list agreement. -/
theorem screened_of_coverage {k : Nat} (level : Array Edges)
    (cover : Erdos580.Equality.CoversRows k level)
    (rows : List Edges)
    (hsame : rows = List.ofFn (fun i : Fin level.size => level[i.val]))
    (hall : ∀ es ∈ rows, ScreenedEdge k es)
    (G : SimpleGraph (Fin (2*k)))
    (hL : (high G k).card = k)
    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (T : SimpleGraph (Fin k)) (hT : T.IsTree) (hfree : ¬ Contains G T) :
    ∃ es ∈ rows, Nonempty (T ≃g pattern k es) ∧
      let m := edgeCount (G.induce (high G k : Set (Fin (2*k))))
      (∃ c : Option (CoreRow k), m ∈ finalRowCases es c) ∧
      (m ∈ residual 0 k es ∨ pathLike k es = true) ∧
      diameterAtMost5 k es = false := by
  obtain ⟨i,⟨e⟩⟩ := cover T hT
  have hi : level[i.val] ∈ rows := by
    rw [hsame]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hno : ¬ Contains G (pattern k level[i.val]) := fun h =>
    hfree (contains_of_target_iso G T _ e h)
  exact ⟨level[i.val],hi,⟨e⟩,hall _ hi G hL hdeg hind
    (e.isTree_iff.mp hT) hno⟩

#print axioms aligned_property
#print axioms screened_batch
#print axioms screened_of_coverage
end Erdos580.Screening
