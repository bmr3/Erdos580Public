import Erdos580.ClassificationBridge
import Erdos580.GraphConnection

namespace Erdos580.Screening
open GraphConnection

/-- The actual triples used by the two degree screens, in their
original orientation and order. No graph semantic claim is built in. -/
def degreeTests (k : Nat) (es : Edges) : List (Nat × Nat × Nat) := Id.run do
  let vs := List.range k
  let leaves := vs.filter (fun v => deg es vs v == 1)
  let F := vs.filter (fun v => !leaves.contains v)
  let col := color k es vs
  if F.length < 3 then return []
  let mut out := []
  for i in [0,1] do
    let a := (F.filter (fun v => col v == i)).length
    let b := F.length-a
    let t := (F.filter (fun v => col v != i)).foldl (fun s v => s+deg es leaves v) 0
    let D := a+t
    if decide (a>0) && decide (b>0) then
      out := out ++ [(a-1,b-1,D-1)]
      let aa := a-(F.filter (fun v => col v == i && deg es F v == 1)).length
      if aa>0 then
        out := out ++ [(aa-1,b-1,D-1)]
  return out

/-- All finite data necessary to justify a degree screen.
The reduced vertex set A is defined by the image of the order. -/
structure RelativeRow (k : Nat) where
  order : Array (Fin k)
  edges : Edges
  colors : Array Bool
  B : Finset (Fin k)
  M : Finset (Fin k)
  a : Nat
  b : Nat
  D : Nat

def RelativeRow.f {k : Nat} (r : RelativeRow k) (i : Fin r.order.size) : Fin k :=
  r.order[i.val]

def RelativeRow.A {k : Nat} (r : RelativeRow k) : Finset (Fin k) :=
  Finset.univ.image r.f

def RelativeRow.Q {k : Nat} (r : RelativeRow k) : SimpleGraph (Fin r.order.size) :=
  pattern _ r.edges

def RelativeRow.c {k : Nat} (r : RelativeRow k) (i : Fin r.order.size) : Bool :=
  r.colors[i.val]?.getD false

def RelativeRow.params {k : Nat} (r : RelativeRow k) : Nat × Nat × Nat :=
  (r.a,r.b,r.D)

def RelativeOK {k : Nat} (es : Edges) (r : RelativeRow k) : Prop :=
  let T := pattern k es
  (∀ i j, r.f i=r.f j → i=j) ∧
  r.A ⊆ r.B ∧
  (∀ i j, T.Adj (r.f i) (r.f j) → r.Q.Adj i j) ∧
  OrderedTree r.Q r.c ∧
  (colorClass r.c false).card ≤ r.a+1 ∧
  (colorClass r.c true).card ≤ r.b+1 ∧
  r.M.card ≤ r.D+1 ∧
  r.a ≤ k ∧
  (∀ i, r.c i=false → r.f i ∈ r.M) ∧
  (∀ x ∈ r.B, x ∉ r.A → x ∈ r.M) ∧
  (∀ x ∈ r.B, x ∉ r.A → ∃ i : Fin r.order.size,
    (∀ y ∈ r.B, T.Adj x y → y=r.f i) ∧ r.c i=true) ∧
  (∀ x, x ∉ r.B → ∃ p ∈ r.B,
    (∀ y, T.Adj x y → y=p) ∧ (∀ i, r.f i=p → r.c i=false))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance relativeOKDecidable {k : Nat} (es : Edges) (r : RelativeRow k) :
    Decidable (RelativeOK es r) := by
  letI : DecidableRel (pattern k es).Adj := patternDecidable k es
  letI : DecidableRel r.Q.Adj := patternDecidable r.order.size r.edges
  -- Resolve the bounded quantifiers separately, with explicit finite types.
  letI : Decidable (∀ i j : Fin r.order.size, r.f i=r.f j → i=j) := inferInstance
  letI : Decidable (r.A ⊆ r.B) := inferInstance
  letI : Decidable (∀ i j : Fin r.order.size,
    (pattern k es).Adj (r.f i) (r.f j) → r.Q.Adj i j) := inferInstance
  letI : Decidable (OrderedTree r.Q r.c) := by
    unfold OrderedTree
    infer_instance
  letI : Decidable (∀ i : Fin r.order.size, r.c i=false → r.f i ∈ r.M) := inferInstance
  letI : Decidable (∀ x : Fin k, x ∈ r.B → x ∉ r.A → x ∈ r.M) := inferInstance
  letI (x : Fin k) : Decidable (∃ i : Fin r.order.size,
    (∀ y : Fin k, y ∈ r.B → (pattern k es).Adj x y → y=r.f i) ∧ r.c i=true) := inferInstance
  letI : Decidable (∀ x : Fin k, x ∈ r.B → x ∉ r.A → ∃ i : Fin r.order.size,
    (∀ y : Fin k, y ∈ r.B → (pattern k es).Adj x y → y=r.f i) ∧ r.c i=true) := inferInstance
  letI (x p : Fin k) : Decidable ((∀ y : Fin k, (pattern k es).Adj x y → y=p) ∧
      (∀ i : Fin r.order.size, r.f i=p → r.c i=false)) := inferInstance
  letI (x : Fin k) : Decidable (∃ p : Fin k, p ∈ r.B ∧
      (∀ y : Fin k, (pattern k es).Adj x y → y=p) ∧
      (∀ i : Fin r.order.size, r.f i=p → r.c i=false)) := inferInstance
  letI : Decidable (∀ x : Fin k, x ∉ r.B → ∃ p : Fin k, p ∈ r.B ∧
      (∀ y : Fin k, (pattern k es).Adj x y → y=p) ∧
      (∀ i : Fin r.order.size, r.f i=p → r.c i=false)) := inferInstance
  unfold RelativeOK
  dsimp only
  infer_instance

/-- A checked row proves an actual embedding whenever the numerical
degree screen rejects the hypothesized density. -/
theorem relativeOK_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (r : RelativeRow k) (h : RelativeOK es r)
    (G : SimpleGraph V) (X Y : Finset V) (hdis : Disjoint X Y)
    (m U : Nat) (hX : X.card=k) (hY : Y.card=k)
    (hE : 2*m+cutEdges G X Y=k*k)
    (hcap : ∀ y ∈ Y, cutDegree G X y≤U)
    (hdeg : ∀ v ∈ X, k≤(neighbors G v).card)
    (hbad : ¬ Feasible k (k*k-2*m) U r.a r.b r.D) :
    Contains G (pattern k es) := by
  classical
  obtain ⟨hi,hAB,hQ,horder,hca,hcb,hM,ha,hmark,hnew,hfirst,hrest⟩ := h
  let g : Fin r.order.size → ↥r.A := fun i =>
    ⟨r.f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hgi : Function.Injective g := fun i j he => hi i j (congrArg Subtype.val he)
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective g ⟨hgi,hgs⟩
  have he : ∀ i, (e i).val=r.f i := fun _ => rfl
  have hinv : ∀ u (hu : u ∈ r.A), r.f (e.symm ⟨u,hu⟩)=u := by
    intro u hu
    have hh := e.apply_symm_apply ⟨u,hu⟩
    exact congrArg Subtype.val hh
  apply contains_of_failed_relative_screen G (pattern k es) X Y hdis
    k m U r.a r.b r.D hX hY ha hE hcap
    r.A r.B r.M hAB e r.Q r.c
  · intro i j hij
    rw [he,he] at hij
    exact hQ i j hij
  · exact horder
  · exact hca
  · exact hcb
  · exact hM
  · intro u hu hc
    have hh := hmark (e.symm ⟨u,hu⟩) hc
    rwa [hinv] at hh
  · exact hnew
  · intro x hxB hxA
    obtain ⟨i,huniq,hcolor⟩ := hfirst x hxB hxA
    have hp : r.f i ∈ r.A := (g i).property
    refine ⟨r.f i,hp,huniq,?_⟩
    have hh : (⟨r.f i,hp⟩ : ↥r.A)=e i := Subtype.ext (he i).symm
    rw [hh,e.symm_apply_apply]
    exact hcolor
  · intro x hx
    obtain ⟨p,hp,huniq,hcol⟩ := hrest x hx
    exact ⟨p,hp,huniq,fun hpA => hcol (e.symm ⟨p,hpA⟩) (hinv p hpA)⟩
  · simpa using hdeg
  · exact hbad

/-- The row list must justify exactly the triples used by the numeric
classifier, including repeated triples. Thus no test can be silently omitted. -/
def RelativeRowsOK {k : Nat} (es : Edges) (rs : List (RelativeRow k)) : Prop :=
  rs.map RelativeRow.params=degreeTests k es ∧ ∀ r ∈ rs, RelativeOK es r

instance relativeRowsOKDecidable {k : Nat} (es : Edges) (rs : List (RelativeRow k)) :
    Decidable (RelativeRowsOK es rs) := by
  unfold RelativeRowsOK
  infer_instance

theorem degreeTests_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (rs : List (RelativeRow k)) (h : RelativeRowsOK es rs)
    (G : SimpleGraph V) (X Y : Finset V) (hdis : Disjoint X Y)
    (m U : Nat) (hX : X.card=k) (hY : Y.card=k)
    (hE : 2*m+cutEdges G X Y=k*k)
    (hcap : ∀ y ∈ Y, cutDegree G X y≤U)
    (hdeg : ∀ v ∈ X, k≤(neighbors G v).card)
    (a b D : Nat) (htest : (a,b,D) ∈ degreeTests k es)
    (hbad : ¬ Feasible k (k*k-2*m) U a b D) :
    Contains G (pattern k es) := by
  rw [← h.1] at htest
  obtain ⟨r,hr,he⟩ := List.mem_map.mp htest
  have hbad' : ¬ Feasible k (k*k-2*m) U r.a r.b r.D := by
    change (r.a,r.b,r.D)=(a,b,D) at he
    have h1 : r.a = a := congrArg Prod.fst he
    have h2 : r.b = b := congrArg (fun x : Nat × Nat × Nat => x.2.1) he
    have h3 : r.D = D := congrArg (fun x : Nat × Nat × Nat => x.2.2) he
    rw [h1,h2,h3]
    exact hbad
  exact relativeOK_sound es r (h.2 r hr) G X Y hdis m U hX hY hE hcap hdeg hbad'

#print axioms relativeOK_sound
#print axioms degreeTests_sound

/-- Reuse the already checked relative layout directly to exclude a
filtered bicore. This removes the need for a separate embedding checker
for the two elementary peeling bounds in Section 3. -/
theorem relativeOK_no_bicore {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (r : RelativeRow k) (h : RelativeOK es r)
    (G : SimpleGraph V) (X Y : Finset V) (hdis : Disjoint X Y)
    (hdeg : ∀ v ∈ X, k ≤ (neighbors G v).card)
    (hfree : ¬ Contains G (pattern k es)) :
    ¬ HasBicore G X (Y.filter (fun y => r.D < cutDegree G X y)) r.a r.b := by
  classical
  obtain ⟨hi,hAB,hQ,horder,hca,hcb,hM,ha,hmark,hnew,hfirst,hrest⟩ := h
  let g : Fin r.order.size → ↥r.A := fun i =>
    ⟨r.f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hgi : Function.Injective g := fun i j he => hi i j (congrArg Subtype.val he)
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective g ⟨hgi,hgs⟩
  have he : ∀ i, (e i).val=r.f i := fun _ => rfl
  have hinv : ∀ u (hu : u ∈ r.A), r.f (e.symm ⟨u,hu⟩)=u := by
    intro u hu
    have hh := e.apply_symm_apply ⟨u,hu⟩
    exact congrArg Subtype.val hh
  apply good_bicore_absent_of_relative_core G (pattern k es) X Y hdis
    r.A r.B r.M hAB e r.Q r.c
    (a := r.a) (b := r.b) (D := r.D)
  · intro i j hij
    rw [he,he] at hij
    exact hQ i j hij
  · exact horder
  · exact hca
  · exact hcb
  · exact hM
  · intro u hu hc
    have hh := hmark (e.symm ⟨u,hu⟩) hc
    rwa [hinv] at hh
  · exact hnew
  · intro x hxB hxA
    obtain ⟨i,huniq,hcolor⟩ := hfirst x hxB hxA
    have hp : r.f i ∈ r.A := (g i).property
    refine ⟨r.f i,hp,huniq,?_⟩
    have hh : (⟨r.f i,hp⟩ : ↥r.A)=e i := Subtype.ext (he i).symm
    rw [hh,e.symm_apply_apply]
    exact hcolor
  · intro x hx
    obtain ⟨p,hp,huniq,hcol⟩ := hrest x hx
    exact ⟨p,hp,huniq,fun hpA => hcol (e.symm ⟨p,hpA⟩) (hinv p hpA)⟩
  · simpa using hdeg
  · exact hfree


/-- When the number of marked high vertices is at most a+1, an
ordinary (a+1,b+1)-bicore is already good enough. Thus the same
witness soundness yields the original rectangular peeling bound. -/
theorem relativeOK_peeling_bound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (r : RelativeRow k) (h : RelativeOK es r)
    (G : SimpleGraph V) (X Y : Finset V) (hdis : Disjoint X Y)
    (hX : X.card = k) (hY : Y.card = k)
    (ha : r.a ≤ k) (hb : r.b ≤ k) (hD : r.D ≤ r.a)
    (hdeg : ∀ v ∈ X, k ≤ (neighbors G v).card)
    (hfree : ¬ Contains G (pattern k es)) :
    cutEdges G X Y + r.a*r.b ≤ k*(r.a+r.b) := by
  classical
  apply balanced_peeling G X Y r.a r.b k hX hY ha hb
  rintro ⟨A,B,hA,hB,hca,hcb,hleft,hright⟩
  apply relativeOK_no_bicore es r h G X Y hdis hdeg hfree
  refine ⟨A,B,hA,?_,hca,hcb,hleft,hright⟩
  intro y hy
  apply Finset.mem_filter.mpr
  refine ⟨hB hy,?_⟩
  have hmon : cutDegree G A y ≤ cutDegree G X y := by
    unfold cutDegree
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hn,hvA⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨hn,hA hvA⟩
  have hd := hright y hy
  omega

/-- The exact two basic orientations used in the lower bound of the
classifier. Empty parts are skipped (the stars are treated separately). -/
def basePeelingTests (k : Nat) (es : Edges) : List (Nat × Nat) := Id.run do
  let vs := List.range k
  let leaves := vs.filter (fun v => deg es vs v == 1)
  let col := color k es vs
  let mut out := []
  for i in [0,1] do
    let Q := vs.filter (fun v => !leaves.contains v || col v == i)
    let a := (Q.filter (fun v => col v == i)).length
    let b := Q.length-a
    if decide (0 < a) && decide (0 < b) then
      out := out ++ [(a-1,b-1)]
  return out

def BasePeelingRowsOK {k : Nat} (es : Edges) (rs : List (RelativeRow k)) : Prop :=
  rs.map (fun r => (r.a,r.b)) = basePeelingTests k es ∧
    ∀ r ∈ rs, RelativeOK es r ∧ r.a ≤ k ∧ r.b ≤ k ∧ r.D ≤ r.a

instance basePeelingRowsOKDecidable {k : Nat} (es : Edges)
    (rs : List (RelativeRow k)) : Decidable (BasePeelingRowsOK es rs) := by
  unfold BasePeelingRowsOK
  infer_instance

/-- Every pair in the elementary classifier lower bound now has a
checked interpretation in an arbitrary normalized host. -/
theorem basePeelingTests_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (rs : List (RelativeRow k)) (h : BasePeelingRowsOK es rs)
    (G : SimpleGraph V) (X Y : Finset V) (hdis : Disjoint X Y)
    (hX : X.card = k) (hY : Y.card = k)
    (hdeg : ∀ v ∈ X, k ≤ (neighbors G v).card)
    (hfree : ¬ Contains G (pattern k es))
    (a b : Nat) (htest : (a,b) ∈ basePeelingTests k es) :
    cutEdges G X Y + a*b ≤ k*(a+b) := by
  rw [← h.1] at htest
  obtain ⟨r,hr,he⟩ := List.mem_map.mp htest
  obtain ⟨hok,ha,hb,hD⟩ := h.2 r hr
  have h1 : r.a = a := congrArg Prod.fst he
  have h2 : r.b = b := congrArg Prod.snd he
  have hc := relativeOK_peeling_bound es r hok G X Y hdis hX hY ha hb hD hdeg hfree
  rw [h1,h2] at hc
  exact hc

#print axioms relativeOK_no_bicore
#print axioms relativeOK_peeling_bound
#print axioms basePeelingTests_sound

end Erdos580.Screening
