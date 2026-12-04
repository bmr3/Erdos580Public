import Erdos580.RefinedPeeling

namespace Erdos580
namespace Screening

/-- Equation (6), with a,b,D shifted by one as in degree_compatibility. -/
def Feasible (k E U a b D : Nat) : Prop :=
  ∃ g : Fin (k+1),
    (D+1)*g.val ≤ E ∧
    (U ≤ D → g.val=0) ∧
    E ≤ U*g.val + min U D*(k-g.val) ∧
    E ≤ min (U*g.val)
      (if b ≤ g.val then b*k+a*g.val-a*b else k*g.val)
        + min U D*(k-g.val)

instance feasibleDecidable (k E U a b D : Nat) :
    Decidable (Feasible k E U a b D) := by
  unfold Feasible
  infer_instance

/-- The arithmetic test is necessary for an actual graph satisfying
the already verified filtered-bicore exclusion. -/
theorem feasible_of_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) (k a b D U : Nat)
    (hX : X.card=k) (hY : Y.card=k) (ha : a ≤ k)
    (hcap : ∀ y ∈ Y, cutDegree G X y ≤ U)
    (hno : ¬ HasBicore G X (Y.filter (fun y => D < cutDegree G X y)) a b) :
    Feasible k (cutEdges G X Y) U a b D := by
  classical
  let Z := Y.filter (fun y => D < cutDegree G X y)
  have hZ : Z.card ≤ k := by
    rw [← hY]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h := degree_compatibility G X Y a b D U (by omega) hcap hno
  change (D+1)*Z.card ≤ cutEdges G X Y ∧
    (U ≤ D → Z.card=0) ∧
    cutEdges G X Y ≤ U*Z.card + min U D*(Y.card-Z.card) ∧
    cutEdges G X Y ≤ min (U*Z.card)
      (if b ≤ Z.card then b*X.card+a*Z.card-a*b else X.card*Z.card)
      + min U D*(Y.card-Z.card) at h
  rw [hX,hY] at h
  exact ⟨⟨Z.card,by omega⟩,h⟩

/-- A negative finite test proves the claimed bicore cannot be absent.
It does not assume a Python classification result. -/
theorem incompatible_forces_bicore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) (k a b D U : Nat)
    (hX : X.card=k) (hY : Y.card=k) (ha : a ≤ k)
    (hcap : ∀ y ∈ Y, cutDegree G X y ≤ U)
    (hbad : ¬ Feasible k (cutEdges G X Y) U a b D) :
    HasBicore G X (Y.filter (fun y => D < cutDegree G X y)) a b := by
  classical
  by_contra hn
  exact hbad (feasible_of_graph G X Y k a b D U hX hY ha hcap hn)

abbrev Edges := List (Nat × Nat)
def adjacent (es : Edges) (u v : Nat) : Bool :=
  u != v && (es.contains (u,v) || es.contains (v,u))

def nbrs (es : Edges) (vs : List Nat) (u : Nat) : List Nat :=
  vs.filter (fun v => adjacent es u v)

def deg (es : Edges) (vs : List Nat) (u : Nat) : Nat := (nbrs es vs u).length

def reachable (es : Edges) (vs : List Nat) (u : Nat) : Nat → List Nat
  | 0 => [u]
  | d+1 =>
    let prev := reachable es vs u d
    vs.filter (fun v => prev.contains v || prev.any (fun w => adjacent es w v))

def color (k : Nat) (es : Edges) (vs : List Nat) (v : Nat) : Nat :=
  (((List.range k).find? (fun d => (reachable es vs 0 d).contains v)).getD k) % 2

def peel (k a b : Nat) : Nat := k*(a+b-2)-(a-1)*(b-1)
def leafBound (k a b : Nat) : Nat :=
  min (peel k a b) (max (peel k (a-1) b) ((a-1)*k+(k-a)*(b-1)))
def ceilHalf (n : Nat) : Nat := (n+1)/2

/-- mode 0: original paper; 1: strict degree cap; 2: all equality
refinements removed; 3: retain core-density equality whenever f-1 divides k.
Arithmetic is evaluated directly on the input graph. -/
def residual (mode k : Nat) (es : Edges) : List Nat := Id.run do
  let vs := List.range k
  let leaves := vs.filter (fun v => deg es vs v == 1)
  let r := leaves.length
  let branch := vs.filter (fun v => decide (2 < deg es vs v))
  if branch.isEmpty || vs.all (fun v => (reachable es vs v 5).length == k) then
    return []
  if branch.length == 1 then
    let center := branch.head!
    if r-2 ≤ (leaves.filter (fun v => adjacent es v center)).length then
      return []
  let col := color k es vs
  let p := (vs.filter (fun v => col v == 1)).length
  let q := k-p
  let ra := (leaves.filter (fun v => col v == 1)).length
  let rb := r-ra
  let f := k-r
  let upper := if mode==2 || (mode==3 && decide (f-1 ∣ k))
    then k*(f-2)/2 else (k*(f-2)-1)/2
  let lower := max (if mode==2 then 2*k else 2*k+1)
    (max (ceilHalf (k*(rb+2)+(p-1)*(q-rb-1)))
      (ceilHalf (k*(ra+2)+(q-1)*(p-ra-1))))
  if upper < lower then return []
  let mut improved := lower
  for i in [0,1] do
    let Q := vs.filter (fun v => !leaves.contains v || col v == i)
    let a := (Q.filter (fun v => col v == i)).length
    let b := Q.length-a
    if decide (2 ≤ a) && decide (2 ≤ b) then
      if Q.any (fun v => deg es Q v == 1 && col v == i) then
        improved := max improved (ceilHalf (k*k-leafBound k a b))
      if Q.any (fun v => deg es Q v == 1 && col v != i) then
        improved := max improved (ceilHalf (k*k-leafBound k b a))
  let F := vs.filter (fun v => !leaves.contains v)
  let ell := fun v => deg es leaves v
  for i in [0,1] do
    let a := (F.filter (fun v => col v == i)).length
    let b := F.length-a
    let P := F.filter (fun v => col v != i && decide (0 < ell v))
    if P.length == 1 && decide (2 ≤ a) && decide (2 ≤ b) then
      let w := P.head!
      if deg es F w == 1 then
        let d := a+ell w-1
        let cap := max (k*d) ((k-a+1)*d+(a-1)*(k-a))
        improved := max improved (ceilHalf (k*k-max cap (peel k a b)))
  let lam := F.foldl (fun l v => max l (ell v)) 0
  let mut out := []
  for m in List.range (upper+1) do
    if improved ≤ m then
      let U := min (k-1) (max (f-1+lam)
        ((if mode==0 || mode==3 then ceilHalf ((k+1)*(f-2))
          else (k+1)*(f-2)/2+1)-m)-1)
      let E := k*k-2*m
      if f < 3 then
        out := m::out
      else if E ≤ k*U then
        let mut ok := true
        for i in [0,1] do
          let a := (F.filter (fun v => col v == i)).length
          let b := f-a
          let t := (F.filter (fun v => col v != i)).foldl (fun s v => s+ell v) 0
          let D := a+t
          if decide (a > 0) && decide (b > 0) then
            if !decide (Feasible k E U (a-1) (b-1) (D-1)) then
              ok := false
            let aa := a-(F.filter (fun v => col v == i && deg es F v == 1)).length
            if aa > 0 then
              if !decide (Feasible k E U (aa-1) (b-1) (D-1)) then
                ok := false
        if ok then out := m::out
  return out.reverse

def counts (mode k : Nat) (xs : Array Edges) : Nat × Nat :=
  xs.foldl (fun s es =>
    let ms := residual mode k es
    (s.1+(if ms.isEmpty then 0 else 1),s.2+ms.length)) (0,0)

#print axioms feasible_of_graph
#print axioms incompatible_forces_bicore
end Screening
end Erdos580
