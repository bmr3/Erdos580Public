import Erdos580.RelativeWitness
import Erdos580.ExceptionalParent
import Erdos580.OneLeaf

namespace Erdos580.Screening
open GraphConnection

/-- A rooted ordering of a specified induced subgraph. The rows are
untrusted; the checker verifies coverage, injectivity, edges, colors,
and root. The same layout is usable for both refined peeling lemmas. -/
def RootOK {k : Nat} (es : Edges) (r : RelativeRow k)
    (C P : Finset (Fin k)) (w : Fin k) (a b : Nat) (side : Bool) : Prop :=
  (∀ i j, r.f i = r.f j → i=j) ∧
  r.A=C ∧
  (∀ i j, (pattern k es).Adj (r.f i) (r.f j) → r.Q.Adj i j) ∧
  OrderedTree r.Q r.c ∧
  (colorClass r.c false).card ≤ a ∧
  (colorClass r.c true).card ≤ b ∧
  (∀ i, r.c i=false ↔ r.f i ∈ P) ∧
  (∃ i : Fin r.order.size, i.val=0 ∧ r.f i=w ∧ r.c i=side)

set_option synthInstance.maxSize 4096 in
instance rootOKDecidable {k : Nat} (es : Edges) (r : RelativeRow k)
    (C P : Finset (Fin k)) (w : Fin k) (a b : Nat) (side : Bool) :
    Decidable (RootOK es r C P w a b side) := by
  letI : DecidableRel (pattern k es).Adj := patternDecidable k es
  letI : DecidableRel r.Q.Adj := patternDecidable r.order.size r.edges
  letI : Decidable (OrderedTree r.Q r.c) := by
    unfold OrderedTree
    infer_instance
  unfold RootOK
  infer_instance

/-- The root can be placed at any prescribed vertex of the correct part.
No host enumeration or unproved existence of a rooted embedding. -/
theorem rootOK_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (r : RelativeRow k)
    (C P : Finset (Fin k)) (w : Fin k) (a b : Nat) (side : Bool)
    (h : RootOK es r C P w a b side)
    (G : SimpleGraph V) (A B : Finset V) (hd : Disjoint A B)
    (ha : a ≤ A.card) (hb : b ≤ B.card)
    (hl : ∀ x ∈ A, b ≤ cutDegree G B x)
    (hr : ∀ y ∈ B, a ≤ cutDegree G A y)
    (z : V) (hz : z ∈ (if side then B else A)) :
    ∃ f : Fin k → V, PartEmbedding G (pattern k es) C P A B f ∧ f w=z := by
  classical
  obtain ⟨hi,hC,hQ,ho,hca,hcb,hcolor,i0,hi0,hw,hs⟩ := h
  let part : Bool → Finset V := fun s => if s then B else A
  have hd' : ∀ s t, s ≠ t → Disjoint (part s) (part t) := by
    intro s t hne
    cases s <;> cases t <;> simp_all [part,hd,hd.symm]
  have hc : ∀ s, (colorClass r.c s).card ≤ (part s).card := by
    intro s
    cases s
    · simpa [part] using hca.trans ha
    · simpa [part] using hcb.trans hb
  have hdeg : ∀ s v, v ∈ part s →
      (colorClass r.c (!s)).card ≤ cutDegree G (part (!s)) v := by
    intro s v hv
    cases s
    · exact hcb.trans (hl v (by simpa [part] using hv))
    · exact hca.trans (hr v (by simpa [part] using hv))
  have hroot : ∀ i : Fin r.order.size, i.val=0 → z ∈ part (r.c i) := by
    intro i hh
    have he : i=i0 := Fin.ext (hh.trans hi0.symm)
    rw [he,hs]
    exact hz
  obtain ⟨g,hgi,hge,hgp,hgz⟩ :=
    rooted_oriented_order_embedding G r.Q r.c part ho hd' hc hdeg z hroot
  let j : Fin r.order.size → ↥C := fun i =>
    ⟨r.f i,by rw [← hC]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hji : Function.Injective j := fun i l he => hi i l (congrArg Subtype.val he)
  have hjs : Function.Surjective j := by
    intro u
    have hu : u.val ∈ r.A := by rw [hC]; exact u.property
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hu
    exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective j ⟨hji,hjs⟩
  have hinv : ∀ u (hu : u ∈ C), r.f (e.symm ⟨u,hu⟩)=u := by
    intro u hu
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u,hu⟩)
  let f : Fin k → V := fun u => if hu : u ∈ C then g (e.symm ⟨u,hu⟩) else z
  have hf : ∀ u (hu : u ∈ C), f u=g (e.symm ⟨u,hu⟩) := by
    intro u hu
    simp [f,hu]
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · intro u hu v hv he
    change u ∈ C at hu
    change v ∈ C at hv
    rw [hf u hu,hf v hv] at he
    exact congrArg Subtype.val (e.symm.injective (hgi he))
  · intro u hu v hv he
    rw [hf u hu,hf v hv]
    apply hge
    apply hQ
    rwa [hinv,hinv]
  · intro u hu hp
    rw [hf u hu]
    have hc' : r.c (e.symm ⟨u,hu⟩)=false :=
      (hcolor _).mpr (by rwa [hinv])
    have hh := hgp (e.symm ⟨u,hu⟩)
    simpa [part,hc'] using hh
  · intro u hu hp
    rw [hf u hu]
    have hc' : r.c (e.symm ⟨u,hu⟩)=true := by
      cases h' : r.c (e.symm ⟨u,hu⟩)
      · exact False.elim (hp (by simpa only [hinv] using (hcolor _).mp h'))
      · rfl
    have hh := hgp (e.symm ⟨u,hu⟩)
    simpa [part,hc'] using hh
  · have hmem : w ∈ C := by
      rw [← hw,← hC]
      exact Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,rfl⟩
    rw [hf w hmem]
    have he : e.symm ⟨w,hmem⟩ = i0 := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hw.symm
    rw [he]
    exact hgz i0 hi0

/-- The parameters used by the exceptional-parent filter in residual. -/
def exceptionalTests (k : Nat) (es : Edges) : List (Nat × Nat × Nat) := Id.run do
  let vs := List.range k
  let L := vs.filter (fun v => deg es vs v == 1)
  let F := vs.filter (fun v => !L.contains v)
  let col := color k es vs
  let mut out := []
  for i in [0,1] do
    let a := (F.filter (fun v => col v == i)).length
    let b := F.length-a
    let P := F.filter (fun v => col v != i && decide (0 < deg es L v))
    if P.length == 1 && decide (2 ≤ a) && decide (2 ≤ b) then
      let w := P.head!
      if deg es F w == 1 then
        out := out ++ [(a,b,a+deg es L w-1)]
  return out

structure ExceptionalRow (k : Nat) where
  C : Finset (Fin k)
  P : Finset (Fin k)
  J : Finset (Fin k)
  w : Fin k
  p : Fin k
  a : Nat
  b : Nat
  D : Nat
  full : RelativeRow k
  reduced : RelativeRow k

def ExceptionalRow.params {k : Nat} (r : ExceptionalRow k) : Nat × Nat × Nat :=
  (r.a,r.b,r.D)

def ExceptionalOK {k : Nat} (es : Edges) (r : ExceptionalRow k) : Prop :=
  let T := pattern k es
  1 ≤ r.a ∧ r.a ≤ k ∧ 1 ≤ r.b ∧ r.b ≤ k ∧
  r.w ∈ r.C ∧ r.p ∈ r.P ∧ r.P ⊆ r.C.erase r.w ∧
  r.P.card ≤ r.a ∧ (r.P ∪ r.J).card ≤ r.D+1 ∧
  (∀ y ∈ r.C, T.Adj r.w y → y=r.p) ∧
  (∀ x ∈ r.J, x ∉ r.C ∧ ∀ y, T.Adj x y → y=r.w) ∧
  (∀ x, x ∉ r.C → x ∉ r.J → ∃ p ∈ r.P, ∀ y, T.Adj x y → y=p) ∧
  RootOK es r.full r.C r.P r.w r.a r.b true ∧
  RootOK es r.reduced (r.C.erase r.w) r.P r.p r.a r.b false

set_option synthInstance.maxSize 4096 in
instance exceptionalOKDecidable {k : Nat} (es : Edges) (r : ExceptionalRow k) :
    Decidable (ExceptionalOK es r) := by
  letI : DecidableRel (pattern k es).Adj := patternDecidable k es
  unfold ExceptionalOK
  dsimp only
  infer_instance

def exceptionalCap (k a b D : Nat) : Nat :=
  max (peel k a b) (max (k*D) ((k-a+1)*D+(a-1)*(k-a)))

theorem exceptionalOK_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (r : ExceptionalRow k) (h : ExceptionalOK es r)
    (G : SimpleGraph V) (X Y : Finset V)
    (hX : X.card=k) (hY : Y.card=k) (hd : Disjoint X Y)
    (hc : X ∪ Y=Finset.univ)
    (hdeg : ∀ x ∈ X, k ≤ (neighbors G x).card)
    (hfree : ¬ Contains G (pattern k es)) :
    cutEdges G X Y ≤ exceptionalCap k r.a r.b r.D := by
  obtain ⟨ha,hak,hb,hbk,hw,hp,hP,hsize,hM,hu,hJ,hrest,hfull,hpartial⟩ := h
  apply exceptional_bound_of_rooted_embeddings G (pattern k es)
    X Y k r.a r.b r.D hX hY hd hc (by simp) ha hak hb hbk hdeg
    r.C r.P r.J r.w r.p hw hp hP hsize hM hu hJ hrest
  · intro A B hA hB hca hcb hl hr y hy
    exact rootOK_sound es r.full r.C r.P r.w r.a r.b true hfull
      G A B (hd.mono hA hB) hca hcb hl hr y (by simpa using hy)
  · intro A B hA hB hca hcb hl hr x hx
    exact rootOK_sound es r.reduced (r.C.erase r.w) r.P r.p r.a r.b false hpartial
      G A B (hd.mono hA hB) hca hcb hl hr x (by simpa using hx)
  · exact hfree

def ExceptionalRowsOK {k : Nat} (es : Edges) (rs : List (ExceptionalRow k)) : Prop :=
  rs.map ExceptionalRow.params=exceptionalTests k es ∧ ∀ r ∈ rs, ExceptionalOK es r

instance exceptionalRowsOKDecidable {k : Nat} (es : Edges) (rs : List (ExceptionalRow k)) :
    Decidable (ExceptionalRowsOK es rs) := by
  unfold ExceptionalRowsOK
  infer_instance

theorem exceptionalTests_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (rs : List (ExceptionalRow k)) (h : ExceptionalRowsOK es rs)
    (G : SimpleGraph V) (X Y : Finset V)
    (hX : X.card=k) (hY : Y.card=k) (hd : Disjoint X Y)
    (hc : X ∪ Y=Finset.univ)
    (hdeg : ∀ x ∈ X, k ≤ (neighbors G x).card)
    (hfree : ¬ Contains G (pattern k es))
    (a b D : Nat) (ht : (a,b,D) ∈ exceptionalTests k es) :
    cutEdges G X Y ≤ exceptionalCap k a b D := by
  rw [← h.1] at ht
  obtain ⟨r,hr,he⟩ := List.mem_map.mp ht
  have h1 : r.a=a := congrArg Prod.fst he
  have h2 : r.b=b := congrArg (fun x : Nat × Nat × Nat => x.2.1) he
  have h3 : r.D=D := congrArg (fun x : Nat × Nat × Nat => x.2.2) he
  have hs := exceptionalOK_sound es r (h.2 r hr) G X Y hX hY hd hc hdeg hfree
  rwa [h1,h2,h3] at hs

#print axioms rootOK_sound
#print axioms exceptionalOK_sound
#print axioms exceptionalTests_sound

/-- A reduced tree with a designated leaf on the first side. The
original omitted leaves may have parents on either host side, but
only on the side whose vertices have the high-degree guarantee. -/
structure OneLeafRow (k : Nat) where
  C : Finset (Fin k)
  P : Finset (Fin k)
  w : Fin k
  p : Fin k
  a : Nat
  b : Nat
  highRight : Bool
  reduced : RelativeRow k

def OneLeafOK {k : Nat} (es : Edges) (r : OneLeafRow k) : Prop :=
  let T := pattern k es
  2 ≤ r.a ∧ r.a ≤ k ∧ 2 ≤ r.b ∧ r.b ≤ k ∧
  r.w ∈ r.P ∧ r.P ⊆ r.C ∧ r.p ∈ r.C.erase r.w ∧
  (r.P.erase r.w).card ≤ r.a-1 ∧
  (∀ y ∈ r.C, T.Adj r.w y → y=r.p) ∧
  (∀ x, x ∉ r.C → ∃ p ∈ r.C, (∀ y, T.Adj x y → y=p) ∧
    (if r.highRight then p ∉ r.P else p ∈ r.P)) ∧
  RootOK es r.reduced (r.C.erase r.w) r.P r.p (r.a-1) r.b true

set_option synthInstance.maxSize 4096 in
instance oneLeafOKDecidable {k : Nat} (es : Edges) (r : OneLeafRow k) :
    Decidable (OneLeafOK es r) := by
  letI : DecidableRel (pattern k es).Adj := patternDecidable k es
  letI (p : Fin k) : Decidable (if r.highRight then p ∉ r.P else p ∈ r.P) := by
    split <;> infer_instance
  unfold OneLeafOK
  dsimp only
  infer_instance

/-- Lemma 3.2, using the original target rather than assuming that
every unoriented copy of the reduced target can be extended. -/
theorem oneLeafOK_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (r : OneLeafRow k) (h : OneLeafOK es r)
    (G : SimpleGraph V) (X Y : Finset V)
    (hX : X.card=k) (hY : Y.card=k) (hd : Disjoint X Y)
    (hdeg : ∀ x ∈ (if r.highRight then Y else X), k ≤ (neighbors G x).card)
    (hfree : ¬ Contains G (pattern k es)) :
    cutEdges G X Y ≤ leafBound k r.a r.b := by
  classical
  obtain ⟨ha,hak,hb,hbk,hwP,hPC,hp,hsize,hu,hrest,hroot⟩ := h
  let T := pattern k es
  have hw := hPC hwP
  have hcap : ∀ A B : Finset V, A ⊆ X → B ⊆ Y →
      r.a-1 ≤ A.card → r.b ≤ B.card →
      (∀ x ∈ A, r.b ≤ cutDegree G B x) →
      (∀ y ∈ B, r.a-1 ≤ cutDegree G A y) →
      ∀ y ∈ B, cutDegree G X y ≤ r.a-1 := by
    intro A B hA hB hca hcb hl hr y hy
    by_contra hn
    obtain ⟨f,⟨hfi,hfe,hfp,hfl⟩,hrootmap⟩ :=
      rootOK_sound es r.reduced (r.C.erase r.w) r.P r.p
        (r.a-1) r.b true hroot G A B (hd.mono hA hB)
        hca hcb hl hr y (by simpa using hy)
    let U := (r.P.erase r.w).image f
    have hU : U.card ≤ r.a-1 :=
      (show U.card ≤ (r.P.erase r.w).card from Finset.card_image_le).trans hsize
    have hsmall : U.card < (neighbors G y ∩ X).card := by
      change ¬ cutDegree G X y ≤ r.a-1 at hn
      change U.card < cutDegree G X y
      omega
    obtain ⟨z,hz,hzU⟩ := free_neighbor (neighbors G y ∩ X) U hsmall
    have hzX := (Finset.mem_inter.mp hz).2
    have hza := (mem_neighbors_iff G y z).mp (Finset.mem_inter.mp hz).1
    have hzfree : ∀ u ∈ r.C.erase r.w, z ≠ f u := by
      intro u hu' he
      by_cases hP : u ∈ r.P
      · exact hzU (Finset.mem_image.mpr ⟨u,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu').1,hP⟩,he.symm⟩)
      · have hzY : z ∈ Y := by rw [he]; exact hB (hfl u hu' hP)
        exact Finset.disjoint_left.mp hd hzX hzY
    obtain ⟨g,hgi,hge,hgw,hkeep⟩ := exceptional_insert_core G T r.C
      r.w r.p hw hp hu f hfi hfe z (by rw [hrootmap]; exact hza) hzfree
    have gh : ∀ u ∈ r.C, u ∈ r.P → g u ∈ X := by
      intro u hu' huP
      by_cases he : u=r.w
      · subst u
        rwa [hgw]
      · have hm : u ∈ r.C.erase r.w := Finset.mem_erase.mpr ⟨he,hu'⟩
        rw [hkeep u hm]
        exact hA (hfp u hm huP)
    have gl : ∀ u ∈ r.C, u ∉ r.P → g u ∈ Y := by
      intro u hu' huP
      have he : u≠r.w := fun h => huP (h ▸ hwP)
      have hm : u ∈ r.C.erase r.w := Finset.mem_erase.mpr ⟨he,hu'⟩
      rw [hkeep u hm]
      exact hB (hfl u hm huP)
    apply hfree
    apply restore_leaves G T r.C g
    refine ⟨hgi,hge,?_⟩
    intro x hx
    obtain ⟨p,hp',huniq,hside⟩ := hrest x hx
    refine ⟨p,hp',huniq,?_⟩
    have hm : g p ∈ (if r.highRight then Y else X) := by
      cases he : r.highRight
      · exact (by simpa [he] using gh p hp' (by simpa [he] using hside))
      · exact (by simpa [he] using gl p hp' (by simpa [he] using hside))
    simpa only [Fintype.card_fin] using hdeg (g p) hm
  have hfull : ¬ HasBicore G X Y (r.a-1) (r.b-1) := by
    rintro ⟨A,B,hA,hB,hca,hcb,hl,hr⟩
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    have h1 := hcap A B hA hB (by omega) (by omega)
      (fun x hx => by have hh := hl x hx; omega)
      (fun x hx => by have hh := hr x hx; omega) y hy
    have h2 := hr y hy
    have h3 := cutDegree_mono_set G y hA
    omega
  have hh := one_leaf_count_from_core_cap G X Y k (r.a-2) (r.b-1)
    hX hY (by omega) (by omega)
    (by
      have he : r.a - 2 + 1 = r.a - 1 := by omega
      rw [he]
      exact hfull)
    (by
      have he : r.a-2+1=r.a-1 := by omega
      have he' : r.b-1+1=r.b := by omega
      simpa only [he,he'] using hcap)
  have h1 : r.a-2+1=r.a-1 := by omega
  have h2 : k-(r.a-2)-2=k-r.a := by omega
  have h3 : r.a-1+(r.b-1)=r.a+r.b-2 := by omega
  have h4 : r.a-2+(r.b-1)=(r.a-1)+r.b-2 := by omega
  have h5 : r.a-1-1=r.a-2 := by omega
  simpa only [leafBound,peel,h1,h2,h3,h4,h5] using hh

/-- Exact orientations and sizes tested by the classifier's Lemma 3.2. -/
def oneLeafTests (k : Nat) (es : Edges) : List (Nat × Nat × Bool) := Id.run do
  let vs := List.range k
  let L := vs.filter (fun v => deg es vs v == 1)
  let col := color k es vs
  let mut out := []
  for i in [0,1] do
    let Q := vs.filter (fun v => !L.contains v || col v == i)
    let a := (Q.filter (fun v => col v == i)).length
    let b := Q.length-a
    if decide (2 ≤ a) && decide (2 ≤ b) then
      if Q.any (fun v => deg es Q v == 1 && col v == i) then
        out := out ++ [(a,b,false)]
      if Q.any (fun v => deg es Q v == 1 && col v != i) then
        out := out ++ [(b,a,true)]
  return out

def OneLeafRow.params {k : Nat} (r : OneLeafRow k) : Nat × Nat × Bool :=
  (r.a,r.b,r.highRight)

def OneLeafRowsOK {k : Nat} (es : Edges) (rs : List (OneLeafRow k)) : Prop :=
  rs.map OneLeafRow.params=oneLeafTests k es ∧ ∀ r ∈ rs, OneLeafOK es r

instance oneLeafRowsOKDecidable {k : Nat} (es : Edges) (rs : List (OneLeafRow k)) :
    Decidable (OneLeafRowsOK es rs) := by
  unfold OneLeafRowsOK
  infer_instance

theorem oneLeafTests_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (rs : List (OneLeafRow k)) (h : OneLeafRowsOK es rs)
    (G : SimpleGraph V) (X Y : Finset V)
    (hX : X.card=k) (hY : Y.card=k) (hd : Disjoint X Y)
    (hdeg : ∀ x ∈ X, k ≤ (neighbors G x).card)
    (hfree : ¬ Contains G (pattern k es))
    (a b : Nat) (s : Bool) (ht : (a,b,s) ∈ oneLeafTests k es) :
    cutEdges G X Y ≤ leafBound k a b := by
  rw [← h.1] at ht
  obtain ⟨r,hr,he⟩ := List.mem_map.mp ht
  have ha : r.a=a := congrArg Prod.fst he
  have hb : r.b=b := congrArg (fun x : Nat × Nat × Bool => x.2.1) he
  have hs : r.highRight=s := congrArg (fun x : Nat × Nat × Bool => x.2.2) he
  cases hside : r.highRight
  · have hh := oneLeafOK_sound es r (h.2 r hr) G X Y hX hY hd
      (by simpa [hside] using hdeg) hfree
    rwa [ha,hb] at hh
  · have hh := oneLeafOK_sound es r (h.2 r hr) G Y X hY hX hd.symm
      (by simpa [hside] using hdeg) hfree
    rw [cutEdges_symm G Y X,ha,hb] at hh
    exact hh

#print axioms oneLeafOK_sound
#print axioms oneLeafTests_sound

end Erdos580.Screening
