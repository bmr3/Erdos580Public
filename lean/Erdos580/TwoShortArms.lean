import Erdos580.ExteriorShortArms

namespace Erdos580
open scoped BigOperators

def TwoShortPaths {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R S : Finset V) (x : V) : Prop :=
  ∃ y∈R, ∃ z∈R, y≠z ∧
    ((G.Adj x y ∧ G.Adj x z) ∨
      (G.Adj x y ∧ ∃ s∈S, G.Adj x s ∧ G.Adj s z) ∨
      (∃ s∈S, ∃ t∈S, s≠t ∧ G.Adj x s ∧ G.Adj s y ∧ G.Adj x t ∧ G.Adj t z))

private theorem two_members {V : Type*} [DecidableEq V] (A : Finset V)
    (h : 2≤A.card) : ∃ y∈A, ∃ z∈A, y≠z := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  have hz : 0<(A.erase y).card := by rw [Finset.card_erase_of_mem hy]; omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hz
  obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
  exact ⟨y,hy,z,hz,hne.symm⟩

private theorem two_short_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L C : Finset V) (hC : C⊆L) (x : V) :
    cutDegree G L x=cutDegree G C x+cutDegree G (L \ C) x := by
  have h := cutEdges_split_right G ({x} : Finset V) L C hC
  simpa only [cutEdges,Finset.sum_singleton] using h

private theorem cut_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (x : V) :
    0<cutDegree G A x ↔ ∃ y∈A, G.Adj x y := by
  classical
  constructor
  · intro h
    obtain ⟨y,hy⟩ := Finset.card_pos.mp h
    obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hy
    exact ⟨y,ha,(mem_neighbors_iff G x y).mp hn⟩
  · rintro ⟨y,hy,hadj⟩
    exact Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr
      ⟨(mem_neighbors_iff G x y).mpr hadj,hy⟩⟩

/-- The two-short-arm argument for a cycle using all but five high
vertices. The second alternative allows one to replace a cycle
vertex by an exterior high vertex in the long arm. -/
theorem two_short_configurations {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : Nat) (L C : Finset V)
    (hL : L.card=k) (hS : Lᶜ.card=k) (hC : C⊆L)
    (hsize : C.card+5=k) (hclo : 7≤C.card) (hchi : C.card≤8)
    (hdeg : ∀ x∈L, k≤(neighbors G x).card) :
    (∃ x∈C, TwoShortPaths G (L \ C) Lᶜ x) ∨
    (∃ x∈C, ∃ y∈L \ C, G.Adj x y ∧
      (∀ w∈C, w≠x → G.Adj x w) ∧
      ∀ U : Finset V, U⊆C → x∉U → U.card=4 →
        ∃ w∈U, ∃ z∈L \ C, z≠y ∧ G.Adj w z) := by
  classical
  let R := L \ C
  let S := Lᶜ
  let D (x : V) := neighbors G x ∩ S
  have hR : R.card=5 := by
    change (L \ C).card=5
    rw [Finset.card_sdiff_of_subset hC,hL]
    omega
  have hDS (x : V) : D x⊆S := Finset.inter_subset_right
  have hsum (x : V) (hx : x∈L) :
      k≤cutDegree G C x+cutDegree G R x+(D x).card := by
    have h1 : cutDegree G L x=cutDegree G C x+cutDegree G R x :=
      two_short_split G L C hC x
    have h2 := degree_split G L x
    change (neighbors G x).card=cutDegree G L x+(D x).card at h2
    have h3 := hdeg x hx
    omega
  have hcommon (x y : V) (h : k<(D x).card+(D y).card) :
      ∃ s∈S, G.Adj x s ∧ G.Adj s y := by
    obtain ⟨s,hs,ht⟩ := common_neighbor (D x) (D y) S (hDS x) (hDS y) (by
      change Lᶜ.card < _
      omega)
    obtain ⟨hsn,hsS⟩ := Finset.mem_inter.mp hs
    exact ⟨s,hsS,(mem_neighbors_iff G x s).mp hsn,
      G.symm ((mem_neighbors_iff G y s).mp (Finset.mem_inter.mp ht).1)⟩
  by_cases hgood : ∃ x∈C, TwoShortPaths G R S x
  · exact Or.inl hgood
  have hbad : ∀ x∈C, ¬ TwoShortPaths G R S x := fun x hx h => hgood ⟨x,hx,h⟩
  have hcap : ∀ x∈C, cutDegree G R x≤1 := by
    intro x hx
    by_contra h
    obtain ⟨y,hy,z,hz,hyz⟩ := two_members (neighbors G x ∩ R) (by
      change 2≤cutDegree G R x
      omega)
    obtain ⟨hyn,hyR⟩ := Finset.mem_inter.mp hy
    obtain ⟨hzn,hzR⟩ := Finset.mem_inter.mp hz
    exact hbad x hx ⟨y,hyR,z,hzR,hyz,Or.inl
      ⟨(mem_neighbors_iff G x y).mp hyn,(mem_neighbors_iff G x z).mp hzn⟩⟩
  have hcross := cutEdges_degree_upper G R C 1 hcap
  rw [cutEdges_symm G R C,Nat.one_mul] at hcross
  have hxb (x : V) (hx : x∈C) : 5≤(D x).card := by
    have h1 := stability_cut_cap G C x hx
    have h2 := hcap x hx
    have h3 := hsum x (hC hx)
    omega
  have hyb (y : V) (hy : y∈R) :
      C.card+1≤cutDegree G C y+(D y).card := by
    have h1 := stability_cut_cap G R y hy
    rw [hR] at h1
    have h2 := hsum y (Finset.mem_sdiff.mp hy).1
    omega
  by_cases hb : ∃ x∈C, ∃ y∈R, G.Adj x y
  · obtain ⟨x,hx,y,hy,hxy⟩ := hb
    have hall : ∀ z∈R, 1≤cutDegree G C z := by
      intro z hz
      by_contra h
      have hzy : z≠y := by
        intro he
        subst z
        have hh := (cut_pos_iff G C y).mpr ⟨x,hx,G.symm hxy⟩
        omega
      have h1 := hxb x hx
      have h2 := hyb z hz
      obtain ⟨s,hs,hxs,hsz⟩ := hcommon x z (by omega)
      exact hbad x hx ⟨y,hy,z,hz,hzy.symm,Or.inr (Or.inl ⟨hxy,s,hs,hxs,hsz⟩)⟩
    have hfind (y : V) (hy : y∈R) :
        ∃ z∈R, z≠y ∧ cutDegree G C z≤1 := by
      by_contra h
      have hlow := cutEdges_degree_lower G C (R.erase y) 2 (by
        intro z hz
        obtain ⟨hzy,hzR⟩ := Finset.mem_erase.mp hz
        by_contra hh
        exact h ⟨z,hzR,hzy,by omega⟩)
      rw [Finset.card_erase_of_mem hy,hR] at hlow
      have he := cutEdges_erase_right G C R y hy
      have hh := hall y hy
      omega
    obtain ⟨y0,hy0,_,hy0cap⟩ := hfind y hy
    have hy0pos := hall y0 hy0
    obtain ⟨x0,hx0,hy0x⟩ := (cut_pos_iff G C y0).mp (by omega)
    have hx0y := G.symm hy0x
    obtain ⟨z,hz,hzy,hzc⟩ := hfind y0 hy0
    have hxd : (D x0).card≤5 := by
      by_contra h
      have hh := hyb z hz
      obtain ⟨s,hs,hxs,hsz⟩ := hcommon x0 z (by omega)
      exact hbad x0 hx0 ⟨y0,hy0,z,hz,hzy.symm,Or.inr (Or.inl ⟨hx0y,s,hs,hxs,hsz⟩)⟩
    have hcx : C.card-1≤cutDegree G C x0 := by
      have h1 := hcap x0 hx0
      have h2 := hsum x0 (hC hx0)
      omega
    have huniv : ∀ w∈C, w≠x0 → G.Adj x0 w := by
      intro w hw hne
      have hsub : neighbors G x0 ∩ C ⊆ C.erase x0 := by
        intro v hv
        exact Finset.mem_erase.mpr ⟨((mem_neighbors_iff G x0 v).mp
          (Finset.mem_inter.mp hv).1).ne.symm,(Finset.mem_inter.mp hv).2⟩
      have he : neighbors G x0 ∩ C=C.erase x0 := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem hx0]
        exact hcx
      have hw' : w∈neighbors G x0 ∩ C := by rw [he]; exact Finset.mem_erase.mpr ⟨hne,hw⟩
      exact (mem_neighbors_iff G x0 w).mp (Finset.mem_inter.mp hw').1
    right
    refine ⟨x0,hx0,y0,hy0,hx0y,huniv,?_⟩
    intro U hUC hxU hU
    by_contra h
    have huniq : ∀ w∈C, G.Adj w y0 → w=x0 := by
      intro w hw hwy
      have hneigh1 : w∈neighbors G y0 ∩ C :=
        Finset.mem_inter.mpr ⟨(mem_neighbors_iff G y0 w).mpr (G.symm hwy),hw⟩
      have hneigh2 : x0∈neighbors G y0 ∩ C :=
        Finset.mem_inter.mpr ⟨(mem_neighbors_iff G y0 x0).mpr hy0x,hx0⟩
      exact (Finset.card_le_one.mp hy0cap) w hneigh1 x0 hneigh2
    have hzero : ∀ w∈U, cutDegree G R w=0 := by
      intro w hw
      by_contra hh
      obtain ⟨v,hv,hwv⟩ := (cut_pos_iff G R w).mp (by omega)
      by_cases hvy : v=y0
      · subst v
        have he := huniq w (hUC hw) hwv
        exact hxU (he ▸ hw)
      · exact h ⟨w,hw,v,hv,hvy,hwv⟩
    have hupper1 := cutEdges_degree_upper G R U 0 (fun w hw => by rw [hzero w hw])
    have hupper2 := cutEdges_degree_upper G R (C \ U) 1
      (fun w hw => hcap w (Finset.mem_sdiff.mp hw).1)
    rw [Finset.card_sdiff_of_subset hUC,hU,Nat.one_mul] at hupper2
    have hspl := cutEdges_split_right G R C U hUC
    have hlow := cutEdges_degree_lower G C R 1 hall
    rw [hR,Nat.one_mul,cutEdges_symm G C R] at hlow
    omega
  · have hzC : ∀ y∈R, cutDegree G C y=0 := by
      intro y hy
      by_contra h
      obtain ⟨x,hx,hadj⟩ := (cut_pos_iff G C y).mp (by omega)
      exact hb ⟨x,hx,y,hy,G.symm hadj⟩
    have hzR : ∀ x∈C, cutDegree G R x=0 := by
      intro x hx
      by_contra h
      obtain ⟨y,hy,hadj⟩ := (cut_pos_iff G R x).mp (by omega)
      exact hb ⟨x,hx,y,hy,hadj⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<C.card by omega)
    obtain ⟨y,hy,z,hz,hyz⟩ := two_members R (by omega)
    have hxd : 6≤(D x).card := by
      have h1 := hsum x (hC hx)
      have h2 := stability_cut_cap G C x hx
      have h3 := hzR x hx
      omega
    have hyd : C.card+1≤(D y).card := by have h := hyb y hy; rw [hzC y hy] at h; omega
    have hzd : C.card+1≤(D z).card := by have h := hyb z hz; rw [hzC z hz] at h; omega
    obtain ⟨s,hsx,hsy⟩ := common_neighbor (D x) (D y) S (hDS x) (hDS y) (by
      change Lᶜ.card < _
      omega)
    have hE := Finset.card_erase_of_mem hsx
    obtain ⟨t,htx,htz⟩ := common_neighbor ((D x).erase s) (D z) S
      ((Finset.erase_subset _ _).trans (hDS x)) (hDS z) (by
        change Lᶜ.card < _
        omega)
    obtain ⟨hts,htx⟩ := Finset.mem_erase.mp htx
    obtain ⟨hsxn,hsS⟩ := Finset.mem_inter.mp hsx
    obtain ⟨htxn,htS⟩ := Finset.mem_inter.mp htx
    exact False.elim (hbad x hx ⟨y,hy,z,hz,hyz,Or.inr (Or.inr
      ⟨s,hsS,t,htS,hts.symm,(mem_neighbors_iff G x s).mp hsxn,
        G.symm ((mem_neighbors_iff G y s).mp (Finset.mem_inter.mp hsy).1),
        (mem_neighbors_iff G x t).mp htxn,
        G.symm ((mem_neighbors_iff G z t).mp (Finset.mem_inter.mp htz).1)⟩)⟩)

#print axioms two_short_configurations

open GraphConnection

abbrev TwoSlot (c : Nat) := Sum (Fin c) (Fin 4)

def twoEnds {c : Nat} (i : Fin c) : Finset (Fin c) :=
  Finset.univ.filter (fun j => let d := (j.val+c-i.val)%c
    d=1 ∨ d=2 ∨ d+2=c ∨ d+1=c)

private theorem twoEnds7 : ∀ i : Fin 7, (twoEnds i).card=4 ∧ i∉twoEnds i := by decide
private theorem twoEnds8 : ∀ i : Fin 8, (twoEnds i).card=4 ∧ i∉twoEnds i := by decide

/-- Slot 0 and slot 1 are exterior high vertices; slots 2 and 3
are low intermediates. The four modes are the actual configurations
of the certified counting theorem. -/
def twoExtra {c : Nat} (i j : Fin c) (m : Fin 4) :
    List (TwoSlot c × TwoSlot c) :=
  if m=0 then [(.inl i,.inr 0),(.inl i,.inr 1)]
  else if m=1 then [(.inl i,.inr 0),(.inl i,.inr 2),(.inr 2,.inr 1)]
  else if m=2 then [(.inl i,.inr 2),(.inr 2,.inr 0),(.inl i,.inr 3),(.inr 3,.inr 1)]
  else [(.inl i,.inr 0),(.inl j,.inr 1)] ++
    (((List.finRange c).filter (fun a => a != i)).map (fun a => (.inl i,.inl a)))

def twoCycleAdj {c : Nat} : TwoSlot c → TwoSlot c → Prop
  | .inl a,.inl b => (pattern c (cycleEdges c)).Adj a b
  | _,_ => False

instance twoCycleAdjDecidable {c : Nat} (u v : TwoSlot c) :
    Decidable (twoCycleAdj u v) := by
  cases u <;> cases v <;> simp only [twoCycleAdj] <;> infer_instance

def twoAllowed {c : Nat} (i j : Fin c) (m : Fin 4) (u v : TwoSlot c) : Prop :=
  twoCycleAdj u v ∨ (u,v) ∈ twoExtra i j m ∨ (v,u) ∈ twoExtra i j m

/-- Executable membership decision for the finite list of extra edges.
Use the element equality instance directly, not classical decidability. -/
private def twoListMem {α : Type*} [DecidableEq α] (a : α) :
    (xs : List α) → Decidable (a ∈ xs)
  | [] => isFalse (by simp)
  | b :: bs => by
    letI : Decidable (a ∈ bs) := twoListMem a bs
    exact decidable_of_iff (a = b ∨ a ∈ bs) List.mem_cons.symm

instance twoAllowedDecidable {c : Nat} (i j : Fin c) (m : Fin 4) (u v : TwoSlot c) :
    Decidable (twoAllowed i j m u v) := by
  letI : DecidableEq (TwoSlot c × TwoSlot c) :=
    inferInstanceAs (DecidableEq ((Fin c ⊕ Fin 4) × (Fin c ⊕ Fin 4)))
  letI : Decidable (twoCycleAdj u v) := twoCycleAdjDecidable u v
  letI : Decidable ((u,v) ∈ twoExtra i j m) := twoListMem (u,v) _
  letI : Decidable ((v,u) ∈ twoExtra i j m) := twoListMem (v,u) _
  unfold twoAllowed
  infer_instance

def twoHigh {c : Nat} : TwoSlot c → Prop
  | .inl _ => True
  | .inr a => a.val<2

instance twoHighDecidable {c : Nat} (u : TwoSlot c) : Decidable (twoHigh u) := by
  cases u <;> simp only [twoHigh] <;> infer_instance

def TwoLayout {k c : Nat} (T : SimpleGraph (Fin k)) (i j : Fin c) (m : Fin 4)
    (A : Finset (Fin k)) (p : Fin k → TwoSlot c) : Prop :=
  (∀ u∈A, ∀ v∈A, p u=p v → u=v) ∧
  (∀ u∈A, ∀ v∈A, T.Adj u v → twoAllowed i j m (p u) (p v)) ∧
  (∀ x, x∉A → ∃ y∈A, twoHigh (p y) ∧ ∀ z, T.Adj x z → z=y)

set_option synthInstance.maxSize 4096 in
instance twoLayoutDecidable {k c : Nat} (T : SimpleGraph (Fin k)) [DecidableRel T.Adj]
    (i j : Fin c) (m : Fin 4) (A : Finset (Fin k)) (p : Fin k → TwoSlot c) :
    Decidable (TwoLayout T i j m A p) := by
  unfold TwoLayout
  infer_instance

theorem two_layout_sound {V : Type*} [Fintype V] [DecidableEq V] {k c : Nat}
    (G : SimpleGraph V) (T : SimpleGraph (Fin k)) (i j : Fin c) (m : Fin 4)
    (A : Finset (Fin k)) (p : Fin k → TwoSlot c) (ev : TwoSlot c → V)
    (hinj : Function.Injective ev)
    (hedge : ∀ u v, twoAllowed i j m u v → G.Adj (ev u) (ev v))
    (hhigh : ∀ u, twoHigh u → k≤(neighbors G (ev u)).card)
    (hok : TwoLayout T i j m A p) : Contains G T := by
  apply restore_leaves G T A (ev ∘ p)
  constructor
  · intro u hu v hv h
    exact hok.1 u hu v hv (hinj h)
  · intro u hu v hv h
    exact hedge _ _ (hok.2.1 u hu v hv h)
  · intro x hx
    obtain ⟨y,hy,hh,ha⟩ := hok.2.2 x hx
    exact ⟨y,hy,ha,by rw [Fintype.card_fin]; exact hhigh _ hh⟩

set_option maxHeartbeats 3000000 in
theorem two_short_cycle_contains {V : Type*} [Fintype V] [DecidableEq V] {k c : Nat}
    (G : SimpleGraph V) (T : SimpleGraph (Fin k)) (L : Finset V)
    (hL : L.card=k) (hS : Lᶜ.card=k) (hc : c=7 ∨ c=8) (hk : c+5=k)
    (hdeg : ∀ x∈L, k≤(neighbors G x).card)
    (f : Fin c → V) (hf : Function.Injective f) (hfin : ∀ i, f i∈L)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (layouts : ∀ i j : Fin c, ∀ m : Fin 4, (m≠3 ∨ j∈twoEnds i) →
      ∃ A p, TwoLayout T i j m A p) :
    Contains G T := by
  classical
  let C := Finset.univ.image f
  let R := L \ C
  let S := Lᶜ
  have hC : C⊆L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfin i
  have hcc : C.card=c := by simp [C,Finset.card_image_of_injective _ hf]
  have finish (i j : Fin c) (m : Fin 4) (hm : m≠3 ∨ j∈twoEnds i)
      (y z s t : V) (hy : y∈R) (hz : z∈R) (hyz : y≠z)
      (hs : s∈S) (ht : t∈S) (hst : s≠t)
      (extra : ∀ u v, (u,v)∈twoExtra i j m →
        G.Adj (Sum.elim f (![y,z,s,t] : Fin 4 → V) u)
          (Sum.elim f (![y,z,s,t] : Fin 4 → V) v)) : Contains G T := by
    let g : Fin 4 → V := ![y,z,s,t]
    let ev : TwoSlot c → V := Sum.elim f g
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hzL := (Finset.mem_sdiff.mp hz).1
    have hys : y≠s := fun h => (Finset.mem_compl.mp hs) (h ▸ hyL)
    have hyt : y≠t := fun h => (Finset.mem_compl.mp ht) (h ▸ hyL)
    have hzs : z≠s := fun h => (Finset.mem_compl.mp hs) (h ▸ hzL)
    have hzt : z≠t := fun h => (Finset.mem_compl.mp ht) (h ▸ hzL)
    have hg : Function.Injective g := by
      intro a b h
      fin_cases a <;> fin_cases b <;>
        simp [g,hyz,hys,hyt,hzs,hzt,hst,Ne.symm hyz,Ne.symm hys,Ne.symm hyt,
          Ne.symm hzs,Ne.symm hzt,Ne.symm hst] at h ⊢
    have hd : ∀ a b, f a≠g b := by
      intro a b h
      fin_cases b
      · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h⟩)
      · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h⟩)
      · change f a = s at h
        exact (Finset.mem_compl.mp hs) (h ▸ hfin a)
      · change f a = t at h
        exact (Finset.mem_compl.mp ht) (h ▸ hfin a)
    have hinj : Function.Injective ev := by
      intro a b h
      rcases a with a|a <;> rcases b with b|b
      · exact congrArg Sum.inl (hf h)
      · exact False.elim (hd a b h)
      · exact False.elim (hd b a h.symm)
      · exact congrArg Sum.inr (hg h)
    have hedge : ∀ a b, twoAllowed i j m a b → G.Adj (ev a) (ev b) := by
      intro a b h
      rcases h with h|h|h
      · rcases a with a|a <;> rcases b with b|b
        · exact hcycle _ _ h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
      · exact extra _ _ h
      · exact G.symm (extra _ _ h)
    have hh : ∀ a, twoHigh a → k≤(neighbors G (ev a)).card := by
      intro a ha
      rcases a with a|a
      · exact hdeg _ (hfin a)
      · change a.val<2 at ha
        fin_cases a
        · exact hdeg y hyL
        · exact hdeg z hzL
        · change 2 < 2 at ha; omega
        · change 3 < 2 at ha; omega
    obtain ⟨A,p,hp⟩ := layouts i j m hm
    exact two_layout_sound G T i j m A p ev hinj hedge hh hp
  obtain ⟨s,hs,t,ht,hst⟩ := two_members S (by change 2≤Lᶜ.card; omega)
  rcases two_short_configurations G k L C hL hS hC (by omega) (by omega) (by omega) hdeg with h|h
  · obtain ⟨x,hx,y,hy,z,hz,hyz,h⟩ := h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rcases h with ⟨ha,hb⟩|⟨ha,s',hs',hb,hd⟩|⟨s',hs',t',ht',hst',ha,hb,hd,he⟩
    · apply finish i i 0 (Or.inl (by decide)) y z s t hy hz hyz hs ht hst
      intro u v hv
      change (u,v) ∈ [(.inl i,.inr 0),(.inl i,.inr 1)] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with he|he
      · have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp only [Prod.fst,Prod.snd] at h1 h2
        rw [h1,h2]
        exact ha
      · have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp only [Prod.fst,Prod.snd] at h1 h2
        rw [h1,h2]
        exact hb
    · obtain ⟨t',ht'⟩ := Finset.card_pos.mp (show 0<(S.erase s').card by rw [Finset.card_erase_of_mem hs']; change 0<Lᶜ.card-1; omega)
      obtain ⟨hne,ht'⟩ := Finset.mem_erase.mp ht'
      apply finish i i 1 (Or.inl (by decide)) y z s' t' hy hz hyz hs' ht' hne.symm
      intro u v hv
      change (u,v) ∈ [(.inl i,.inr 0),(.inl i,.inr 2),(.inr 2,.inr 1)] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with he|he|he
      all_goals
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp only [Prod.fst,Prod.snd] at h1 h2
        rw [h1,h2]
        first | exact ha | exact hb | exact hd
    · apply finish i i 2 (Or.inl (by decide)) y z s' t' hy hz hyz hs' ht' hst'
      intro u v hv
      change (u,v) ∈ [(.inl i,.inr 2),(.inr 2,.inr 0),(.inl i,.inr 3),(.inr 3,.inr 1)] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with he'|he'|he'|he'
      all_goals
        have h1 := congrArg Prod.fst he'
        have h2 := congrArg Prod.snd he'
        simp only [Prod.fst,Prod.snd] at h1 h2
        rw [h1,h2]
        first | exact ha | exact hb | exact hd | exact he
  · obtain ⟨x,hx,y,hy,ha,hu,hex⟩ := h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have hEnds : (twoEnds i).card=4 ∧ i∉twoEnds i := by
      exact (show ∀ (d : Nat), (d=7 ∨ d=8) → ∀ a : Fin d, (twoEnds a).card=4 ∧ a∉twoEnds a from by
        intro d hd a
        rcases hd with rfl|rfl
        · exact twoEnds7 a
        · exact twoEnds8 a) c hc i
    let U := (twoEnds i).image f
    have hUC : U⊆C := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have hnot : f i∉U := by
      intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact hEnds.2 (hf he ▸ hj)
    have hU : U.card=4 := by
      change ((twoEnds i).image f).card=4
      rw [Finset.card_image_of_injective _ hf,hEnds.1]
    obtain ⟨w,hw,z,hz,hzy,hb⟩ := hex U hUC hnot hU
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    apply finish i j 3 (Or.inr hj) y z s t hy hz hzy.symm hs ht hst
    intro u v hv
    change (u,v) ∈ [(.inl i,.inr 0),(.inl j,.inr 1)] ++
      (((List.finRange c).filter (fun a => a != i)).map (fun a => (.inl i,.inl a))) at hv
    rcases List.mem_append.mp hv with hh|hh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with he|he
      all_goals
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp only [Prod.fst,Prod.snd] at h1 h2
        rw [h1,h2]
        first | exact ha | exact hb
    · obtain ⟨a,ha',he⟩ := List.mem_map.mp hh
      have hne : a≠i := by
        have h := (List.mem_filter.mp ha').2
        simpa using h
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [Prod.fst,Prod.snd] at h1 h2
      rw [← h1,← h2]
      exact hu _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩) (fun h => hne (hf h))

#print axioms two_short_cycle_contains
end Erdos580
