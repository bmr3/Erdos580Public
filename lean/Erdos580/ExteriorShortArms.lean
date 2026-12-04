import Erdos580.ExceptionalSpider

namespace Erdos580
open GraphConnection
open scoped BigOperators

def ExteriorTailOK {k c q : Nat} (T : SimpleGraph (Fin k)) (i : Fin c) (A : Finset (Fin k))
    (H : Finset (Fin q)) (p : Fin k → Sum (Fin c) (Fin q)) : Prop :=
  (∀ u∈A, ∀ v∈A, p u=p v → u=v) ∧
  (∀ u∈A, ∀ v∈A, T.Adj u v →
      exceptionalTailAdj i (p u) (p v)) ∧
  (∀ x, x∉A → ∃ y∈A, exceptionalGood H (p y) ∧
      ∀ z, T.Adj x z → z=y)

set_option synthInstance.maxSize 4096 in
instance exteriorTailOKDecidable {k c q : Nat} (T : SimpleGraph (Fin k)) [DecidableRel T.Adj] (i : Fin c) (A : Finset (Fin k))
    (H : Finset (Fin q)) (p : Fin k → Sum (Fin c) (Fin q)) :
    Decidable (ExteriorTailOK T i A H p) := by
  unfold ExteriorTailOK
  infer_instance

theorem exterior_tail_sound {V : Type*} [Fintype V] [DecidableEq V] {k c q : Nat}
    (G : SimpleGraph V) (T : SimpleGraph (Fin k)) (i : Fin c) (f : Fin c → V) (g : Fin q → V)
    (A : Finset (Fin k)) (H : Finset (Fin q)) (p : Fin k → Sum (Fin c) (Fin q))
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ a b, f a≠g b)
    (hcycle : ∀ a b, (pattern c (cycleEdges c)).Adj a b → G.Adj (f a) (f b))
    (hjoin : ∀ b : Fin q, b.val=0 → G.Adj (f i) (g b))
    (htail : ∀ a b : Fin q, a.val+1=b.val → G.Adj (g a) (g b))
    (hdeg : ∀ a, k≤(neighbors G (f a)).card)
    (htdeg : ∀ b∈H, k≤(neighbors G (g b)).card)
    (hok : ExteriorTailOK T i A H p) : Contains G T := by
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
  apply restore_leaves G T A (ev ∘ p)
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

private theorem exterior_cycle_adj {V : Type*} (G : SimpleGraph V)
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

private theorem exterior_cut_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L C : Finset V) (hC : C⊆L) (x : V) :
    cutDegree G L x=cutDegree G C x+cutDegree G (L \ C) x := by
  have h := cutEdges_split_right G ({x} : Finset V) L C hC
  simpa only [cutEdges,Finset.sum_singleton] using h

private theorem exterior_zero_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (x : V)
    (h : ∀ y∈A, ¬ G.Adj x y) : cutDegree G A x=0 := by
  classical
  rw [cutDegree_eq_sum]
  apply Finset.sum_eq_zero
  intro y hy
  simp [h y hy]

/-- Maximality of the high-side cycle bounds an exterior high vertex's
cycle neighborhood, without any assumption about cycles in the full host. -/
private theorem exterior_high_half {V : Type*} [Fintype V] [DecidableEq V]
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

set_option maxHeartbeats 2000000 in
theorem exterior_middle {k c : Nat} (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k)) (L : Finset (Fin (2*k)))
    (hL : L.card=k) (hdeg : ∀ x∈L, k≤(neighbors G x).card)
    (hc : 0<c) (hr : c+2≤k)
    (hbound : k < (k-c)*((c+1)/2+1))
    (hsum : k < (c+1)/2+1+(c+1))
    (hsecond : k < 2*(c+1)-1)
    (p : Fin c → (L : Set (Fin (2*k))))
    (hp : CycleSequence (G.induce (L : Set (Fin (2*k)))) (by omega) p)
    (hno : ¬ ∃ q : Fin (c+1) → (L : Set (Fin (2*k))),
      CycleSequence (G.induce (L : Set (Fin (2*k)))) (by omega) q)
    (A B : Finset (Fin k))
    (layout3 : ∀ i : Fin c, ∃ p, ExteriorTailOK T i A ({0,2} : Finset (Fin 3)) p)
    (layout4 : ∀ i : Fin c, ∃ p, ExteriorTailOK T i B (∅ : Finset (Fin 4)) p) :
    Contains G T := by
  classical
  let f : Fin c → Fin (2*k) := Subtype.val ∘ p
  let C := Finset.univ.image f
  let R := L \ C
  let S := Lᶜ
  let D (x : Fin (2*k)) := neighbors G x ∩ S
  have hf : Function.Injective f := Subtype.val_injective.comp hp.1.1
  have hfin : ∀ i, f i∈L := fun i => (p i).property
  have hcycle : ∀ a b, (pattern c (cycleEdges c)).Adj a b → G.Adj (f a) (f b) :=
    fun a b h => exterior_cycle_adj (G.induce (L : Set (Fin (2*k)))) (by omega) p hp a b h
  have hC : C⊆L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfin i
  have hcc : C.card=c := by
    change (Finset.univ.image f).card=c
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have hR : R.card=k-c := by
    change (L \ C).card=k-c
    rw [Finset.card_sdiff_of_subset hC,hL,hcc]
  have hS : S.card=k := by
    change Lᶜ.card=k
    rw [Finset.card_compl,Fintype.card_fin,hL]
    omega
  have hD : ∀ x, D x⊆S := fun _ => Finset.inter_subset_right
  have hout : ∀ y∈R, ∀ i, f i≠y := by
    intro y hy i he
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  have hlarge : ∀ y∈R, (c+1)/2+1≤(D y).card := by
    intro y hy
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hh := exterior_high_half G L (by omega : 0<c) p hp hno y hyL (hout y hy)
    change 2*cutDegree G C y≤c at hh
    have hRcap := stability_cut_cap G R y hy
    rw [hR] at hRcap
    have hs : cutDegree G L y = cutDegree G C y + cutDegree G R y :=
      exterior_cut_split G L C hC y
    have htotal := degree_split G L y
    change (neighbors G y).card=cutDegree G L y+(D y).card at htotal
    have hdy := hdeg y hyL
    omega
  let boundary (y : Fin (2*k)) : Prop := ∃ i, G.Adj (f i) y
  have hnon : ∀ y∈R, ¬ boundary y → c+1≤(D y).card := by
    intro y hy h
    have hzero : cutDegree G C y=0 := by
      apply exterior_zero_cut G C y
      intro x hx ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact h ⟨i,G.symm ha⟩
    have hr := stability_cut_cap G R y hy
    rw [hR] at hr
    have hs : cutDegree G L y = cutDegree G C y + cutDegree G R y :=
      exterior_cut_split G L C hC y
    have ht := degree_split G L y
    change (neighbors G y).card=cutDegree G L y+(D y).card at ht
    have hd := hdeg y (Finset.mem_sdiff.mp hy).1
    omega
  have hex3 (i : Fin c) (y z s : Fin (2*k)) (hy : y∈R) (hz : z∈R) (hyz : y≠z)
      (hs : s∈S) (ha : G.Adj (f i) y) (hb : G.Adj y s) (hd : G.Adj s z) :
      Contains G T := by
    let g : Fin 3 → Fin (2*k) := ![y,s,z]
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
    have htd : ∀ a∈({0,2} : Finset (Fin 3)), k≤(neighbors G (g a)).card := by
      intro a ha
      have h1 := hdeg y (Finset.mem_sdiff.mp hy).1
      have h2 := hdeg z (Finset.mem_sdiff.mp hz).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h1
      · exact h2
    obtain ⟨w,hok⟩ := layout3 i
    exact exterior_tail_sound G T i f g A {0,2} w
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
      apply exterior_zero_cut G R (f i)
      intro v hv ha
      exact hnon' v hv ⟨i,ha⟩
    have hxC : f i∈C := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hxcap := stability_cut_cap G C (f i) hxC
    rw [hcc] at hxcap
    have hsplit : cutDegree G L (f i) = cutDegree G C (f i) + cutDegree G R (f i) :=
      exterior_cut_split G L C hC (f i)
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
    let g : Fin 4 → Fin (2*k) := ![s,y,t,z]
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
    obtain ⟨w,hok⟩ := layout4 i
    exact hfree (exterior_tail_sound G T i f g B ∅ w
      hf hgi hdg hcycle hj htail4 (fun a => hdeg _ (hfin a)) (by simp) hok)


#print axioms exterior_tail_sound
#print axioms exterior_middle
end Erdos580
