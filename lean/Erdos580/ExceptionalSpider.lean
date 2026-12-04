import Erdos580.CircumferenceStability
import Erdos580.CircumferenceEquality
import Erdos580.Spider444

namespace Erdos580
open GraphConnection
open scoped BigOperators

/-- The two long arms lie on the cycle; the third is a path outside it.
Only the omitted leaf parents need degree thirteen. -/
def exceptionalTailAdj {c q : Nat} (i : Fin c) :
    Sum (Fin c) (Fin q) → Sum (Fin c) (Fin q) → Prop
  | .inl a, .inl b => (pattern c (cycleEdges c)).Adj a b
  | .inl a, .inr b => a=i ∧ b.val=0
  | .inr a, .inl b => b=i ∧ a.val=0
  | .inr a, .inr b => a.val+1=b.val ∨ b.val+1=a.val

instance exceptionalTailAdjDecidable {c q : Nat} (i : Fin c) :
    DecidableRel (exceptionalTailAdj (q := q) i) := by
  intro u v
  cases u <;> cases v <;> simp only [exceptionalTailAdj] <;> infer_instance

def exceptionalGood {c q : Nat} (H : Finset (Fin q)) :
    Sum (Fin c) (Fin q) → Prop
  | .inl _ => True
  | .inr a => a∈H

instance exceptionalGoodDecidable {c q : Nat} (H : Finset (Fin q))
    (u : Sum (Fin c) (Fin q)) : Decidable (exceptionalGood H u) := by
  cases u <;> simp only [exceptionalGood] <;> infer_instance

def ExceptionalTailOK {c q : Nat} (i : Fin c) (A : Finset (Fin 13))
    (H : Finset (Fin q)) (p : Fin 13 → Sum (Fin c) (Fin q)) : Prop :=
  (∀ u∈A, ∀ v∈A, p u=p v → u=v) ∧
  (∀ u∈A, ∀ v∈A, (pattern 13 spider444Edges).Adj u v →
      exceptionalTailAdj i (p u) (p v)) ∧
  (∀ x, x∉A → ∃ y∈A, exceptionalGood H (p y) ∧
      ∀ z, (pattern 13 spider444Edges).Adj x z → z=y)

set_option synthInstance.maxSize 4096 in
instance exceptionalTailOKDecidable {c q : Nat} (i : Fin c) (A : Finset (Fin 13))
    (H : Finset (Fin q)) (p : Fin 13 → Sum (Fin c) (Fin q)) :
    Decidable (ExceptionalTailOK i A H p) := by
  unfold ExceptionalTailOK
  infer_instance

def exceptionalArmSlot {c : Nat} (i : Fin c) (u : Fin 13) : Fin c :=
  ⟨(i.val+(match u.val with
      | 1 => 1 | 2 => 2 | 3 => 3
      | 4 => c-1 | 5 => c-2 | 6 => c-3 | _ => 0))%c,
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def exceptionalTail3 {c : Nat} (i : Fin c) (u : Fin 13) : Sum (Fin c) (Fin 3) :=
  match u.val with
  | 7 => .inr 0 | 8 => .inr 1 | 9 => .inr 2
  | _ => .inl (exceptionalArmSlot i u)

def exceptionalTail4 {c : Nat} (i : Fin c) (u : Fin 13) : Sum (Fin c) (Fin 4) :=
  match u.val with
  | 7 => .inr 0 | 8 => .inr 1 | 9 => .inr 2 | 12 => .inr 3
  | _ => .inl (exceptionalArmSlot i u)

def exceptionalCore : Finset (Fin 13) := {0,1,2,3,4,5,6,7,8,9}
def exceptionalCorePlus : Finset (Fin 13) := insert 12 exceptionalCore

private theorem exceptional_layout3_8 : ∀ i : Fin 8,
    ExceptionalTailOK i exceptionalCore {0,2} (exceptionalTail3 i) := by native_decide
private theorem exceptional_layout4_8 : ∀ i : Fin 8,
    ExceptionalTailOK i exceptionalCorePlus ∅ (exceptionalTail4 i) := by native_decide
private theorem exceptional_layout3_9 : ∀ i : Fin 9,
    ExceptionalTailOK i exceptionalCore {0,2} (exceptionalTail3 i) := by native_decide
private theorem exceptional_layout3_10 : ∀ i : Fin 10,
    ExceptionalTailOK i exceptionalCore {0,2} (exceptionalTail3 i) := by native_decide
private theorem exceptional_layout3_11 : ∀ i : Fin 11,
    ExceptionalTailOK i exceptionalCore {0,2} (exceptionalTail3 i) := by native_decide
private theorem exceptional_layout4_9 : ∀ i : Fin 9,
    ExceptionalTailOK i exceptionalCorePlus ∅ (exceptionalTail4 i) := by native_decide
private theorem exceptional_layout4_10 : ∀ i : Fin 10,
    ExceptionalTailOK i exceptionalCorePlus ∅ (exceptionalTail4 i) := by native_decide
private theorem exceptional_layout4_11 : ∀ i : Fin 11,
    ExceptionalTailOK i exceptionalCorePlus ∅ (exceptionalTail4 i) := by native_decide

theorem exceptional_tail_sound {V : Type*} [Fintype V] [DecidableEq V] {c q : Nat}
    (G : SimpleGraph V) (i : Fin c) (f : Fin c → V) (g : Fin q → V)
    (A : Finset (Fin 13)) (H : Finset (Fin q)) (p : Fin 13 → Sum (Fin c) (Fin q))
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ a b, f a≠g b)
    (hcycle : ∀ a b, (pattern c (cycleEdges c)).Adj a b → G.Adj (f a) (f b))
    (hjoin : ∀ b : Fin q, b.val=0 → G.Adj (f i) (g b))
    (htail : ∀ a b : Fin q, a.val+1=b.val → G.Adj (g a) (g b))
    (hdeg : ∀ a, 13≤(neighbors G (f a)).card)
    (htdeg : ∀ b∈H, 13≤(neighbors G (g b)).card)
    (hok : ExceptionalTailOK i A H p) : Contains G (pattern 13 spider444Edges) := by
  classical
  let ev : Sum (Fin c) (Fin q) → V := Sum.elim f g
  have hi : Function.Injective ev := by
    intro u v h
    rcases u with a|a <;> rcases v with b|b
    · exact congrArg Sum.inl (hf h)
    · exact False.elim (hd a b h)
    · exact False.elim (hd b a h.symm)
    · exact congrArg Sum.inr (hg h)
  have he : ∀ u v, exceptionalTailAdj i u v → G.Adj (ev u) (ev v) := by
    intro u v h
    rcases u with a|a <;> rcases v with b|b
    · exact hcycle _ _ h
    · obtain ⟨rfl,hb⟩ := h
      exact hjoin b hb
    · obtain ⟨rfl,ha⟩ := h
      exact G.symm (hjoin a ha)
    · rcases h with h | h
      · exact htail _ _ h
      · exact G.symm (htail _ _ h)
  apply restore_leaves G (pattern 13 spider444Edges) A (ev ∘ p)
  constructor
  · intro u hu v hv h
    exact hok.1 u hu v hv (hi h)
  · intro u hu v hv h
    exact he _ _ (hok.2.1 u hu v hv h)
  · intro x hx
    obtain ⟨y,hy,hyH,hadj⟩ := hok.2.2 x hx
    refine ⟨y,hy,hadj,?_⟩
    rw [Fintype.card_fin]
    cases h : p y with
    | inl a => simpa only [Function.comp_apply,h,ev,Sum.elim_inl] using hdeg a
    | inr a =>
      have ha : a∈H := by simpa only [h,exceptionalGood] using hyH
      simpa only [Function.comp_apply,h,ev,Sum.elim_inr] using htdeg a ha

private theorem exceptional_cycle_adj {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (u v : Fin c) (h : (pattern c (cycleEdges c)).Adj u v) :
    G.Adj (z u) (z v) := by
  have step (a b : Fin c) (h : (a.val,b.val)∈cycleEdges c) :
      a.val+1=b.val ∨ (a.val+1=c ∧ b.val=0) := by
    unfold cycleEdges at h
    obtain ⟨j,_,he⟩ := List.mem_map.mp h
    have h1 : j=a.val := congrArg Prod.fst he
    have h2 : (j+1)%c=b.val := congrArg Prod.snd he
    rw [h1] at h2
    by_cases hlt : a.val+1<c
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt hlt] at h2)
    · have ha := a.isLt
      have hEq : a.val+1=c := by omega
      rw [hEq,Nat.mod_self] at h2
      exact Or.inr ⟨hEq,h2.symm⟩
  rcases h.2 with h | h
  · exact cycle_adjacency G hc z hz u v (step u v h)
  · exact G.symm (cycle_adjacency G hc z hz v u (step v u h))

private theorem exceptional_cut_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L C : Finset V) (hC : C⊆L) (x : V) :
    cutDegree G L x=cutDegree G C x+cutDegree G (L \ C) x := by
  have h := cutEdges_split_right G ({x} : Finset V) L C hC
  simpa only [cutEdges,Finset.sum_singleton] using h

private theorem exceptional_zero_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (x : V)
    (h : ∀ y∈A, ¬ G.Adj x y) : cutDegree G A x=0 := by
  classical
  rw [cutDegree_eq_sum]
  apply Finset.sum_eq_zero
  intro y hy
  simp [h y hy]

/-- Maximality of the high-side cycle bounds an exterior high vertex's
cycle neighborhood, without any assumption about cycles in the full host. -/
private theorem exceptional_high_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) {c : Nat} (hc : 0<c)
    (p : Fin c → (L : Set V)) (hp : CycleSequence (G.induce (L : Set V)) hc p)
    (hno : ¬ ∃ q : Fin (c+1) → (L : Set V),
      CycleSequence (G.induce (L : Set V)) (by omega) q)
    (y : V) (hy : y∈L) (hout : ∀ i, (p i).val≠y) :
    2*cutDegree G (Finset.univ.image (Subtype.val ∘ p)) y≤c := by
  classical
  let K := G.induce (L : Set V)
  let b : (L : Set V) := ⟨y,hy⟩
  have hb : ∀ i, p i≠b := fun i h => hout i (congrArg Subtype.val h)
  have hh := cycle_neighbor_half K hc p hp b hb hno
  let N := neighbors K b ∩ Finset.univ.image p
  have he : N.image Subtype.val = neighbors G y ∩ Finset.univ.image (Subtype.val ∘ p) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hvN,hvC⟩ := Finset.mem_inter.mp hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvC
      exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G y _).mpr
        ((mem_neighbors_iff K b _).mp hvN),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    · intro hx
      obtain ⟨hn,hc'⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc'
      exact Finset.mem_image.mpr ⟨p i,Finset.mem_inter.mpr
        ⟨(mem_neighbors_iff K b _).mpr ((mem_neighbors_iff G y _).mp hn),
          Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,rfl⟩
  unfold cutDegree
  rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]
  exact hh

private theorem exceptional_layout3 {c : Nat} (hc : 8≤c) (hc' : c≤11) (i : Fin c) :
    ExceptionalTailOK i exceptionalCore {0,2} (exceptionalTail3 i) := by
  have h : c=8 ∨ c=9 ∨ c=10 ∨ c=11 := by omega
  rcases h with h|h|h|h
  · subst c; exact exceptional_layout3_8 i
  · subst c; exact exceptional_layout3_9 i
  · subst c; exact exceptional_layout3_10 i
  · subst c; exact exceptional_layout3_11 i

private theorem exceptional_layout4 {c : Nat} (hc : 8≤c) (hc' : c≤11) (i : Fin c) :
    ExceptionalTailOK i exceptionalCorePlus ∅ (exceptionalTail4 i) := by
  have h : c=8 ∨ c=9 ∨ c=10 ∨ c=11 := by omega
  rcases h with h|h|h|h
  · subst c; exact exceptional_layout4_8 i
  · subst c; exact exceptional_layout4_9 i
  · subst c; exact exceptional_layout4_10 i
  · subst c; exact exceptional_layout4_11 i

private theorem exceptional_outside8 (c : Nat) (hc : 8≤c) (hc' : c≤11) :
    13 < (13-c)*((c+1)/2+1) ∧ 13 < (c+1)/2+1+c+1 := by
  interval_cases c <;> decide

set_option maxHeartbeats 2000000 in
/-- The two short-cycle constructions of the exceptional spider.
Their leaf restorations are checked on the actual labeled tree. -/
theorem exceptional_cycle_middle (G : SimpleGraph (Fin 26)) (L : Finset (Fin 26))
    (hL : L.card=13) (hdeg : ∀ x∈L, 13≤(neighbors G x).card)
    {c : Nat} (hc : 8≤c) (hc' : c≤11)
    (p : Fin c → (L : Set (Fin 26)))
    (hp : CycleSequence (G.induce (L : Set (Fin 26))) (by omega) p)
    (hno : ¬ ∃ q : Fin (c+1) → (L : Set (Fin 26)),
      CycleSequence (G.induce (L : Set (Fin 26))) (by omega) q) :
    Contains G (pattern 13 spider444Edges) := by
  classical
  let f : Fin c → Fin 26 := Subtype.val ∘ p
  let C := Finset.univ.image f
  let R := L \ C
  let S := Lᶜ
  let D (x : Fin 26) := neighbors G x ∩ S
  have hf : Function.Injective f := Subtype.val_injective.comp hp.1.1
  have hfin : ∀ i, f i∈L := fun i => (p i).property
  have hcycle : ∀ a b, (pattern c (cycleEdges c)).Adj a b → G.Adj (f a) (f b) :=
    fun a b h => exceptional_cycle_adj (G.induce (L : Set (Fin 26))) (by omega) p hp a b h
  have hC : C⊆L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfin i
  have hcc : C.card=c := by
    change (Finset.univ.image f).card=c
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have hR : R.card=13-c := by
    change (L \ C).card=13-c
    rw [Finset.card_sdiff_of_subset hC,hL,hcc]
  have hS : S.card=13 := by
    change Lᶜ.card=13
    rw [Finset.card_compl,Fintype.card_fin,hL]
  have hD : ∀ x, D x⊆S := fun _ => Finset.inter_subset_right
  have hout : ∀ y∈R, ∀ i, f i≠y := by
    intro y hy i he
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  have hlarge : ∀ y∈R, (c+1)/2+1≤(D y).card := by
    intro y hy
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hh := exceptional_high_half G L (by omega : 0<c) p hp hno y hyL (hout y hy)
    change 2*cutDegree G C y≤c at hh
    have hRcap := stability_cut_cap G R y hy
    rw [hR] at hRcap
    have hs : cutDegree G L y = cutDegree G C y + cutDegree G R y :=
      exceptional_cut_split G L C hC y
    have htotal := degree_split G L y
    change (neighbors G y).card=cutDegree G L y+(D y).card at htotal
    have hdy := hdeg y hyL
    omega
  let boundary (y : Fin 26) : Prop := ∃ i, G.Adj (f i) y
  have hnon : ∀ y∈R, ¬ boundary y → c+1≤(D y).card := by
    intro y hy h
    have hzero : cutDegree G C y=0 := by
      apply exceptional_zero_cut G C y
      intro x hx ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact h ⟨i,G.symm ha⟩
    have hr := stability_cut_cap G R y hy
    rw [hR] at hr
    have hs : cutDegree G L y = cutDegree G C y + cutDegree G R y :=
      exceptional_cut_split G L C hC y
    have ht := degree_split G L y
    change (neighbors G y).card=cutDegree G L y+(D y).card at ht
    have hd := hdeg y (Finset.mem_sdiff.mp hy).1
    omega
  have hex3 (i : Fin c) (y z s : Fin 26) (hy : y∈R) (hz : z∈R) (hyz : y≠z)
      (hs : s∈S) (ha : G.Adj (f i) y) (hb : G.Adj y s) (hd : G.Adj s z) :
      Contains G (pattern 13 spider444Edges) := by
    let g : Fin 3 → Fin 26 := ![y,s,z]
    have hys : y≠s := fun h => (Finset.mem_compl.mp hs) (h ▸ (Finset.mem_sdiff.mp hy).1)
    have hzs : z≠s := fun h => (Finset.mem_compl.mp hs) (h ▸ (Finset.mem_sdiff.mp hz).1)
    have hgs : Function.Injective g := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [g]
    have hf_g : ∀ a b, f a≠g b := by
      intro a b
      fin_cases b
      · exact hout y hy a
      · intro h
        change f a = s at h
        exact (Finset.mem_compl.mp hs) (h ▸ hfin a)
      · exact hout z hz a
    have hjoin : ∀ a : Fin 3, a.val=0 → G.Adj (f i) (g a) := by
      intro a h
      have ha' : a = 0 := Fin.ext h
      subst a
      exact ha
    have ht : ∀ a b : Fin 3, a.val+1=b.val → G.Adj (g a) (g b) := by
      intro a b h
      fin_cases a <;> fin_cases b <;> norm_num at h <;> first | exact hb | exact hd
    have htd : ∀ a∈({0,2} : Finset (Fin 3)), 13≤(neighbors G (g a)).card := by
      intro a ha
      have h1 := hdeg y (Finset.mem_sdiff.mp hy).1
      have h2 := hdeg z (Finset.mem_sdiff.mp hz).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h1
      · exact h2
    have hok := exceptional_layout3 hc hc' i
    exact exceptional_tail_sound G i f g exceptionalCore {0,2} (exceptionalTail3 i)
      hf hgs hf_g hcycle hjoin ht (fun a => hdeg _ (hfin a)) htd hok
  by_contra hfree
  have hdisj : ∀ y∈R, boundary y → ∀ z∈R, y≠z → Disjoint (D y) (D z) := by
    intro y hy hby z hz hyz
    apply Finset.disjoint_left.mpr
    intro s hsy hsz
    obtain ⟨i,ha⟩ := hby
    obtain ⟨hsyn,hsS⟩ := Finset.mem_inter.mp hsy
    have hszn := (Finset.mem_inter.mp hsz).1
    exact hfree (hex3 i y z s hy hz hyz hsS ha
      ((mem_neighbors_iff G y s).mp hsyn) (G.symm ((mem_neighbors_iff G z s).mp hszn)))
  by_cases hboundary : ∃ y∈R, boundary y
  · obtain ⟨y,hy,hby⟩ := hboundary
    have hall : ∀ z∈R, boundary z := by
      intro z hz
      by_contra hn
      have hne : y≠z := fun h => hn (h ▸ hby)
      have h1 := hlarge y hy
      have h2 := hnon z hz hn
      have hs := (exceptional_outside8 c hc hc').2
      obtain ⟨s,hs1,hs2⟩ := common_neighbor (D y) (D z) S (hD y) (hD z) (by omega)
      exact Finset.disjoint_left.mp (hdisj y hy hby z hz hne) hs1 hs2
    have hcap : ∀ s∈S, cutDegree G R s≤1 := by
      intro s hs
      by_contra hn
      let N := neighbors G s ∩ R
      have hN : 2≤N.card := by change 2≤cutDegree G R s; omega
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<N.card by omega)
      have hE : 0<(N.erase y).card := by rw [Finset.card_erase_of_mem hy]; omega
      obtain ⟨z,hz⟩ := Finset.card_pos.mp hE
      obtain ⟨hzy,hzN⟩ := Finset.mem_erase.mp hz
      obtain ⟨hyn,hyR⟩ := Finset.mem_inter.mp hy
      obtain ⟨hzn,hzR⟩ := Finset.mem_inter.mp hzN
      have hsy : s∈D y := Finset.mem_inter.mpr ⟨(mem_neighbors_iff G y s).mpr
        (G.symm ((mem_neighbors_iff G s y).mp hyn)),hs⟩
      have hsz : s∈D z := Finset.mem_inter.mpr ⟨(mem_neighbors_iff G z s).mpr
        (G.symm ((mem_neighbors_iff G s z).mp hzn)),hs⟩
      exact Finset.disjoint_left.mp (hdisj y hyR (hall y hyR) z hzR hzy.symm) hsy hsz
    have hupper := cutEdges_degree_upper G R S 1 hcap
    have hlarge' : ∀ y ∈ R, (c+1)/2+1 ≤ cutDegree G S y := hlarge
    have hlower := cutEdges_degree_lower G S R ((c+1)/2+1) hlarge'
    rw [cutEdges_symm G S R,hR] at hlower
    rw [hS] at hupper
    have hh := (exceptional_outside8 c hc hc').1
    rw [Nat.mul_comm] at hlower
    omega
  · have hR2 : 2≤R.card := by omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<R.card by omega)
    have hE : 0<(R.erase y).card := by rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨z,hz'⟩ := Finset.card_pos.mp hE
    obtain ⟨hzy,hz⟩ := Finset.mem_erase.mp hz'
    let i : Fin c := ⟨0,by omega⟩
    have hnon' : ∀ y∈R, ¬ boundary y := fun y hy h => hboundary ⟨y,hy,h⟩
    have hxzero : cutDegree G R (f i)=0 := by
      apply exceptional_zero_cut G R (f i)
      intro v hv ha
      exact hnon' v hv ⟨i,ha⟩
    have hxC : f i∈C := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hxcap := stability_cut_cap G C (f i) hxC
    rw [hcc] at hxcap
    have hsplit : cutDegree G L (f i) = cutDegree G C (f i) + cutDegree G R (f i) :=
      exceptional_cut_split G L C hC (f i)
    have htot := degree_split G L (f i)
    change (neighbors G (f i)).card=cutDegree G L (f i)+(D (f i)).card at htot
    have hdx := hdeg _ (hfin i)
    have hdy := hnon y hy (hnon' y hy)
    have hdz := hnon z hz (hnon' z hz)
    obtain ⟨s,hsx,hsy⟩ := common_neighbor (D (f i)) (D y) S (hD _) (hD y) (by omega)
    have hEcard : ((D y).erase s).card=(D y).card-1 := Finset.card_erase_of_mem hsy
    obtain ⟨t,hty,htz⟩ := common_neighbor ((D y).erase s) (D z) S
      ((Finset.erase_subset _ _).trans (hD y)) (hD z) (by omega)
    obtain ⟨hts,hty'⟩ := Finset.mem_erase.mp hty
    have hsS := (Finset.mem_inter.mp hsy).2
    have htS := (Finset.mem_inter.mp hty').2
    have ha := (mem_neighbors_iff G (f i) s).mp (Finset.mem_inter.mp hsx).1
    have hb := G.symm ((mem_neighbors_iff G y s).mp (Finset.mem_inter.mp hsy).1)
    have hd := (mem_neighbors_iff G y t).mp (Finset.mem_inter.mp hty').1
    have he := G.symm ((mem_neighbors_iff G z t).mp (Finset.mem_inter.mp htz).1)
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hzL := (Finset.mem_sdiff.mp hz).1
    have hys : y≠s := fun h => (Finset.mem_compl.mp hsS) (h ▸ hyL)
    have hzs : z≠s := fun h => (Finset.mem_compl.mp hsS) (h ▸ hzL)
    have hyt : y≠t := fun h => (Finset.mem_compl.mp htS) (h ▸ hyL)
    have hzt : z≠t := fun h => (Finset.mem_compl.mp htS) (h ▸ hzL)
    let g : Fin 4 → Fin 26 := ![s,y,t,z]
    have hgi : Function.Injective g := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp [g,hys,hzs,hyt,hzt,hzy,hts,Ne.symm hys,Ne.symm hzs,Ne.symm hyt,Ne.symm hzt,Ne.symm hzy,Ne.symm hts] at h ⊢
    have hdg : ∀ a b, f a≠g b := by
      intro a b
      fin_cases b
      · intro h
        change f a = s at h
        exact (Finset.mem_compl.mp hsS) (h ▸ hfin a)
      · exact hout y hy a
      · intro h
        change f a = t at h
        exact (Finset.mem_compl.mp htS) (h ▸ hfin a)
      · exact hout z hz a
    have hj : ∀ a : Fin 4, a.val=0 → G.Adj (f i) (g a) := by
      intro a h
      have ha' : a = 0 := Fin.ext h
      subst a
      exact ha
    have htail4 : ∀ a b : Fin 4, a.val+1=b.val → G.Adj (g a) (g b) := by
      intro a b h
      fin_cases a <;> fin_cases b <;> norm_num at h <;> first | exact hb | exact hd | exact he
    have hok := exceptional_layout4 hc hc' i
    exact hfree (exceptional_tail_sound G i f g exceptionalCorePlus ∅ (exceptionalTail4 i)
      hf hgi hdg hcycle hj htail4 (fun a => hdeg _ (hfin a)) (by simp) hok)

/-- All cycles of length at least nine are covered by the original
analytic spider argument, with maximality only in the middle range. -/
theorem exceptional_of_long_cycle (G : SimpleGraph (Fin 26))
    (hL : (high G 13).card=13)
    (hm' : edgeCount (G.induce (high G 13 : Set (Fin 26)))≤51)
    (hcycle : ∃ (c : Nat) (hc : 0<c) (p : Fin c → (high G 13 : Set (Fin 26))),
      8≤c ∧ CycleSequence (G.induce (high G 13 : Set (Fin 26))) hc p) :
    Contains G (pattern 13 spider444Edges) := by
  classical
  let L := high G 13
  let H := G.induce (L : Set (Fin 26))
  have hn : Fintype.card (L : Set (Fin 26))=13 := (Fintype.card_coe L).trans hL
  have hd : ∀ x∈L, 13≤(neighbors G x).card := fun x hx => (mem_high_iff G 13 x).mp hx
  have hS : Lᶜ.card=13 := by
    rw [Finset.card_compl,Fintype.card_fin]
    change 26-L.card=13
    have hh : L.card=13 := hL
    omega
  obtain ⟨c,hc,p,h9,hp⟩ := hcycle
  let A := (Finset.range 14).filter
    (fun d => ∃ (hd : 0<d) (q : Fin d → (L : Set (Fin 26))), CycleSequence H hd q)
  have hcard : c≤13 := by
    have h := Fintype.card_le_of_injective p hp.1.1
    rw [Fintype.card_fin,hn] at h
    exact h
  have hcA : c∈A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨hc,p,hp⟩⟩
  let hA : A.Nonempty := ⟨c,hcA⟩
  let d := A.max' hA
  obtain ⟨hd14,hdpos,q,hq⟩ := Finset.mem_filter.mp (Finset.max'_mem A hA)
  have hd9 : 8≤d := h9.trans (Finset.le_max' A c hcA)
  have hd13 : d≤13 := by have h := Finset.mem_range.mp hd14; omega
  by_cases hmid : d≤11
  · have hno : ¬ ∃ r : Fin (d+1) → (L : Set (Fin 26)), CycleSequence H (by omega) r := by
      rintro ⟨r,hr⟩
      have hmem : d+1∈A := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),⟨by omega,r,hr⟩⟩
      have h := Finset.le_max' A (d+1) hmem
      change d+1≤d at h
      omega
    exact exceptional_cycle_middle G L hL hd hd9 hmid q hq hno
  · have hcase : d=12 ∨ d=13 := by omega
    exact spider444_long_cycle G L (Subtype.val ∘ q) hcase
      (Subtype.val_injective.comp hq.1.1) (fun i => (q i).property)
      (fun u v h => exceptional_cycle_adj H hdpos q hq u v h) hd hS hm'

theorem exceptional_dense_exclusion (G : SimpleGraph (Fin 26))
    (hL : (high G 13).card=13)
    (hm : 46≤edgeCount (G.induce (high G 13 : Set (Fin 26))))
    (hm' : edgeCount (G.induce (high G 13 : Set (Fin 26)))≤51) :
    Contains G (pattern 13 spider444Edges) := by
  obtain ⟨c,hc,p,h9,hp⟩ := cycle9_of_13_edges46 _ ((Fintype.card_coe (high G 13)).trans hL) hm
  exact exceptional_of_long_cycle G hL hm' ⟨c,hc,p,by omega,hp⟩

/-- Explicit core placement in the two K7 blocks of the equality graph. -/
private def exceptionalCliqueMap : Fin 10 → Fin 13 := ![6,0,1,2,3,4,5,7,8,9]
private theorem exceptionalCliqueMap_inj : Function.Injective exceptionalCliqueMap := by decide
private theorem exceptionalCliqueMap_adj : ∀ u v : Fin 10,
    (pattern 10 spider444CoreEdges).Adj u v →
    (pattern 13 twoClique7Edges).Adj (exceptionalCliqueMap u) (exceptionalCliqueMap v) := by native_decide

theorem exceptional_of_two_cliques (G : SimpleGraph (Fin 26))
    (h : Contains (G.induce (high G 13 : Set (Fin 26))) (pattern 13 twoClique7Edges)) :
    Contains G (pattern 13 spider444Edges) := by
  obtain ⟨f,hf,ha⟩ := h
  let g : Fin 10 → Fin 26 := fun i => (f (exceptionalCliqueMap i)).val
  apply spider444_extend_core G g
  · exact Subtype.val_injective.comp (hf.comp exceptionalCliqueMap_inj)
  · intro u v h
    exact ha (exceptionalCliqueMap_adj u v h)
  · intro u _
    exact (mem_high_iff G 13 _).mp (f (exceptionalCliqueMap u)).property

theorem exceptional_all_residual (G : SimpleGraph (Fin 26))
    (hL : (high G 13).card=13)
    (hm : 42≤edgeCount (G.induce (high G 13 : Set (Fin 26))))
    (hm' : edgeCount (G.induce (high G 13 : Set (Fin 26)))≤51) :
    Contains G (pattern 13 spider444Edges) := by
  let H := G.induce (high G 13 : Set (Fin 26))
  have hn : Fintype.card (high G 13 : Set (Fin 26))=13 :=
    (Fintype.card_coe (high G 13)).trans hL
  rcases dense13_cycle_or_two_cliques H hn hm with hc | hshape
  · exact exceptional_of_long_cycle G hL hm' hc
  · exact exceptional_of_two_cliques G hshape

#print axioms exceptional_of_two_cliques
#print axioms exceptional_all_residual
#print axioms exceptional_tail_sound
#print axioms exceptional_cycle_middle
#print axioms exceptional_of_long_cycle
#print axioms exceptional_dense_exclusion
end Erdos580
