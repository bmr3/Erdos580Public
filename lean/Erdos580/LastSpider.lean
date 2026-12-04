import Erdos580.ExteriorShortArms
import Erdos580.NearTwoCliques
import Erdos580.SpiderCycleSelection

namespace Erdos580
open GraphConnection
open scoped BigOperators

private theorem last_union_card {V : Type*} [DecidableEq V] {A B : Finset V}
    (h : Disjoint A B) : (A∪B).card=A.card+B.card := by
  have hh := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp h,Finset.card_empty,Nat.add_zero] at hh
  exact hh

private theorem last_three_disjoint {V : Type*} [DecidableEq V]
    (S A B C : Finset V) (hA : A⊆S) (hB : B⊆S) (hC : C⊆S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    A.card+B.card+C.card≤S.card := by
  have h : Disjoint (A∪B) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hc
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Finset.disjoint_left.mp hac hx hc
    · exact Finset.disjoint_left.mp hbc hx hc
  have hs : (A∪B)∪C⊆S := Finset.union_subset (Finset.union_subset hA hB) hC
  have hh := Finset.card_le_card hs
  rw [last_union_card h,last_union_card hab] at hh
  exact hh

private theorem last_four_disjoint {V : Type*} [DecidableEq V]
    (S A B C D : Finset V) (hA : A⊆S) (hB : B⊆S) (hC : C⊆S) (hD : D⊆S)
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D) :
    A.card+B.card+C.card+D.card≤S.card := by
  have h : Disjoint (A∪B) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hc
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Finset.disjoint_left.mp hac hx hc
    · exact Finset.disjoint_left.mp hbc hx hc
  have h' : Disjoint ((A∪B)∪C) D := by
    apply Finset.disjoint_left.mpr
    intro x hx hd
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hx with hx|hx
      · exact Finset.disjoint_left.mp had hx hd
      · exact Finset.disjoint_left.mp hbd hx hd
    · exact Finset.disjoint_left.mp hcd hx hd
  have hs : ((A∪B)∪C)∪D⊆S := Finset.union_subset
    (Finset.union_subset (Finset.union_subset hA hB) hC) hD
  have hh := Finset.card_le_card hs
  rw [last_union_card h',last_union_card h,last_union_card hab] at hh
  exact hh

/-- Five outside high vertices with at least five low neighbors each
cannot avoid an alternating path with three distinct high vertices,
starting at a boundary vertex. Nonboundary vertices have nine low
neighbors. This is the final low-side set-family argument. -/
theorem last_alternating_tail {V : Type*} [DecidableEq V]
    (R S : Finset V) (D : V → Finset V) (boundary : V → Prop)
    (hR : R.card=5) (hS : S.card=13)
    (hsub : ∀ x∈R, D x⊆S) (hbig : ∀ x∈R, 5≤(D x).card)
    (hnon : ∀ x∈R, ¬ boundary x → 9≤(D x).card)
    (hb : ∃ x∈R, boundary x) :
    ∃ y∈R, ∃ z∈R, ∃ w∈R, boundary y ∧ y≠z ∧ y≠w ∧ z≠w ∧
      ∃ s∈D y, ∃ t∈D w, s∈D z ∧ t∈D z ∧ s≠t := by
  classical
  by_contra h
  have forbid (y z w : V) (hy : y∈R) (hz : z∈R) (hw : w∈R)
      (hyb : boundary y) (hyz : y≠z) (hyw : y≠w) (hzw : z≠w)
      (s t : V) (hsy : s∈D y) (hsz : s∈D z) (htz : t∈D z) (htw : t∈D w) :
      s=t := by
    by_contra hst
    exact h ⟨y,hy,z,hz,w,hw,hyb,hyz,hyw,hzw,s,hsy,t,htw,hsz,htz,hst⟩
  by_cases hall : ∀ x∈R, boundary x
  · have notriple (y z w s : V) (hy : y∈R) (hz : z∈R) (hw : w∈R)
        (hyz : y≠z) (hyw : y≠w) (hzw : z≠w)
        (hsy : s∈D y) (hsz : s∈D z) (hsw : s∈D w) : False := by
      obtain ⟨v,hv,hv'⟩ := free_neighbor R ({y,z,w} : Finset V) (by
        have hc : ({y,z,w} : Finset V).card≤3 := by
          rw [Finset.card_insert_of_notMem (by simp [hyz,hyw]),
            Finset.card_insert_of_notMem (by simp [hzw]),Finset.card_singleton]
        omega)
      have hvy : v≠y := fun he => hv' (by simp [he])
      have hvz : v≠z := fun he => hv' (by simp [he])
      have hvw : v≠w := fun he => hv' (by simp [he])
      have dis (a b d : V) (ha : a∈R) (hb' : b∈R) (hd : d∈R)
          (hab : a≠b) (hda : d≠a) (hdb : d≠b) (hsa : s∈D a) (hsd : s∈D d) :
          Disjoint ((D a).erase s) ((D b).erase s) := by
        apply Finset.disjoint_left.mpr
        intro t hta htb
        obtain ⟨hts,hta⟩ := Finset.mem_erase.mp hta
        have hh := forbid d a b hd ha hb' (hall d hd) hda hdb hab s t hsd hsa hta
          (Finset.mem_erase.mp htb).2
        exact hts hh.symm
      have hb1 := dis y z w hy hz hw hyz hyw.symm hzw.symm hsy hsw
      have hb2 := dis y w z hy hw hz hyw hyz.symm hzw hsy hsz
      have hb3 := dis z w y hz hw hy hzw hyz hyw hsz hsy
      have hb4 := dis y v z hy hv hz hvy.symm hyz.symm hvz.symm hsy hsz
      have hb5 := dis z v y hz hv hy hvz.symm hyz hvy.symm hsz hsy
      have hb6 := dis w v y hw hv hy hvw.symm hyw hvy.symm hsw hsy
      have hs' (a : V) (ha : a∈R) : (D a).erase s⊆S :=
        (Finset.erase_subset _ _).trans (hsub a ha)
      have h4 (a : V) (ha : a∈R) : 4≤((D a).erase s).card := by
        have hh := hbig a ha
        by_cases hs : s∈D a
        · rw [Finset.card_erase_of_mem hs]; omega
        · rw [Finset.erase_eq_of_notMem hs]; omega
      have hc := last_four_disjoint S ((D y).erase s) ((D z).erase s)
        ((D w).erase s) ((D v).erase s) (hs' y hy) (hs' z hz) (hs' w hw) (hs' v hv)
        hb1 hb2 hb4 hb3 hb5 hb6
      have h1 := h4 y hy
      have h2 := h4 z hz
      have h3 := h4 w hw
      have h4' := h4 v hv
      omega
    let B (y : V) := R.filter (fun z => z=y ∨ ¬ Disjoint (D y) (D z))
    have hBs (y : V) : B y⊆R := Finset.filter_subset _ _
    have hB (y : V) (hy : y∈R) : (B y).card≤2 := by
      have hmem : y∈B y := Finset.mem_filter.mpr ⟨hy,Or.inl rfl⟩
      have h1 : ((B y).erase y).card≤1 := by
        apply Finset.card_le_one.mpr
        intro z hz w hw
        by_contra hzw
        obtain ⟨hzy,hzB⟩ := Finset.mem_erase.mp hz
        obtain ⟨hwy,hwB⟩ := Finset.mem_erase.mp hw
        obtain ⟨hzR,hz'⟩ := Finset.mem_filter.mp hzB
        obtain ⟨hwR,hw'⟩ := Finset.mem_filter.mp hwB
        have hznd : ¬ Disjoint (D y) (D z) := hz'.resolve_left hzy
        have hwnd : ¬ Disjoint (D y) (D w) := hw'.resolve_left hwy
        rw [Finset.disjoint_left] at hznd hwnd
        push_neg at hznd hwnd
        obtain ⟨s,hsy,hsz⟩ := hznd
        obtain ⟨t,hty,htw⟩ := hwnd
        have he := forbid z y w hzR hy hwR (hall z hzR) hzy hzw hwy.symm s t hsz hsy hty htw
        rw [← he] at htw
        exact notriple y z w s hy hzR hwR hzy.symm hwy.symm hzw hsy hsz htw
      rw [Finset.card_erase_of_mem hmem] at h1
      omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<R.card by omega)
    have hBy := hB y hy
    obtain ⟨z,hz,hzB⟩ := free_neighbor R (B y) (by omega)
    have hBz := hB z hz
    have hcard : (B y∪B z).card≤4 := by
      have hh := Finset.card_union_add_card_inter (B y) (B z)
      omega
    obtain ⟨w,hw,hwB⟩ := free_neighbor R (B y∪B z) (by omega)
    have hdis (a b : V) (hb : b∈R) (hn : b∉B a) : Disjoint (D a) (D b) := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hb,Or.inr h⟩)
    have hc := last_three_disjoint S (D y) (D z) (D w)
      (hsub y hy) (hsub z hz) (hsub w hw) (hdis y z hz hzB)
      (hdis y w hw (fun h => hwB (Finset.mem_union_left _ h)))
      (hdis z w hw (fun h => hwB (Finset.mem_union_right _ h)))
    have h1 := hbig y hy
    have h2 := hbig z hz
    have h3 := hbig w hw
    omega
  · push_neg at hall
    obtain ⟨z,hz,hzb⟩ := hall
    obtain ⟨y,hy,hyb⟩ := hb
    have hyz : y≠z := fun he => hzb (he ▸ hyb)
    have h9 := hnon z hz hzb
    have h5 := hbig y hy
    obtain ⟨s,hsy,hsz⟩ := common_neighbor (D y) (D z) S (hsub y hy) (hsub z hz) (by omega)
    obtain ⟨w,hw,hw'⟩ := free_neighbor R ({y,z} : Finset V) (by simp [hyz,hR])
    have hwy : w≠y := fun he => hw' (by simp [he])
    have hwz : w≠z := fun he => hw' (by simp [he])
    have hwb : boundary w := by
      by_contra hn
      have hw9 := hnon w hw hn
      have hc := Finset.card_erase_of_mem hsz
      obtain ⟨t,htz,htw⟩ := common_neighbor ((D z).erase s) (D w) S
        ((Finset.erase_subset _ _).trans (hsub z hz)) (hsub w hw) (by omega)
      obtain ⟨hts,htz'⟩ := Finset.mem_erase.mp htz
      exact hts (forbid y z w hy hz hw hyb hyz hwy.symm hwz.symm s t hsy hsz htz' htw).symm
    have h5w := hbig w hw
    obtain ⟨t,htz,htw⟩ := common_neighbor (D z) (D w) S (hsub z hz) (hsub w hw) (by omega)
    have he := forbid y z w hy hz hw hyb hyz hwy.symm hwz.symm s t hsy hsz htz htw
    subst t
    have hsy' : (D y).erase s⊆S \ D z := by
      intro u hu
      obtain ⟨hus,huY⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_sdiff.mpr ⟨hsub y hy huY,?_⟩
      intro huZ
      exact hus (forbid w z y hw hz hy hwb hwz hwy hyz.symm s u htw hsz huZ huY).symm
    have hsw' : (D w).erase s⊆S \ D z := by
      intro u hu
      obtain ⟨hus,huW⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_sdiff.mpr ⟨hsub w hw huW,?_⟩
      intro huZ
      exact hus (forbid y z w hy hz hw hyb hyz hwy.symm hwz.symm s u hsy hsz huZ huW).symm
    have hcard : (S \ D z).card≤4 := by rw [Finset.card_sdiff_of_subset (hsub z hz)]; omega
    have hycard := Finset.card_erase_of_mem hsy
    have hwcard := Finset.card_erase_of_mem htw
    obtain ⟨u,huY,huW⟩ := common_neighbor ((D y).erase s) ((D w).erase s)
      (S \ D z) hsy' hsw' (by omega)
    obtain ⟨hus,huY⟩ := Finset.mem_erase.mp huY
    have hh := forbid y w z hy hw hz hyb hwy.symm hyz hwz u s huY
      (Finset.mem_erase.mp huW).2 htw hsz
    exact hus hh

#print axioms last_alternating_tail
private theorem last_cycle_adj {V : Type*} (G : SimpleGraph V)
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

private theorem last_cut_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L C : Finset V) (hC : C⊆L) (x : V) :
    cutDegree G L x=cutDegree G C x+cutDegree G (L \ C) x := by
  have h := cutEdges_split_right G ({x} : Finset V) L C hC
  simpa only [cutEdges,Finset.sum_singleton] using h

private theorem last_zero_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (x : V)
    (h : ∀ y∈A, ¬ G.Adj x y) : cutDegree G A x=0 := by
  classical
  rw [cutDegree_eq_sum]
  apply Finset.sum_eq_zero
  intro y hy
  simp [h y hy]

/-- Maximality of the high-side cycle bounds an exterior high vertex's
cycle neighborhood, without any assumption about cycles in the full host. -/
private theorem last_high_half {V : Type*} [Fintype V] [DecidableEq V]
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

set_option maxHeartbeats 3000000 in
theorem last_spider_cycle8 (G : SimpleGraph (Fin 26)) (T : SimpleGraph (Fin 13))
    (L : Finset (Fin 26)) (hL : L.card=13) (hdeg : ∀ x∈L, 13≤(neighbors G x).card)
    (p : Fin 8 → (L : Set (Fin 26)))
    (hp : CycleSequence (G.induce (L : Set (Fin 26))) (by decide) p)
    (hno : ¬ ∃ q : Fin 9 → (L : Set (Fin 26)),
      CycleSequence (G.induce (L : Set (Fin 26))) (by decide) q)
    (A B : Finset (Fin 13))
    (layout5 : ∀ i : Fin 8, ∃ p, ExteriorTailOK T i A (∅ : Finset (Fin 5)) p)
    (layout4 : ∀ i : Fin 8, ∃ p, ExteriorTailOK T i B ({1,3} : Finset (Fin 4)) p) :
    Contains G T := by
  classical
  let f : Fin 8 → Fin 26 := Subtype.val ∘ p
  let C := Finset.univ.image f
  let R := L \ C
  let S := Lᶜ
  let D (x : Fin 26) := neighbors G x ∩ S
  have hf : Function.Injective f := Subtype.val_injective.comp hp.1.1
  have hfin : ∀ i, f i∈L := fun i => (p i).property
  have hcycle : ∀ a b, (pattern 8 (cycleEdges 8)).Adj a b → G.Adj (f a) (f b) :=
    fun a b h => last_cycle_adj (G.induce (L : Set (Fin 26))) (by omega) p hp a b h
  have hC : C⊆L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfin i
  have hcc : C.card=8 := by
    change (Finset.univ.image f).card=8
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have hR : R.card=13-8 := by
    change (L \ C).card=13-8
    rw [Finset.card_sdiff_of_subset hC,hL,hcc]
  have hS : S.card=13 := by
    change Lᶜ.card=13
    rw [Finset.card_compl,Fintype.card_fin,hL]
  have hD : ∀ x, D x⊆S := fun _ => Finset.inter_subset_right
  have hout : ∀ y∈R, ∀ i, f i≠y := by
    intro y hy i he
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  have hlarge : ∀ y∈R, 5≤(D y).card := by
    intro y hy
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hh := last_high_half G L (by decide : 0<8) p hp hno y hyL (hout y hy)
    change 2*cutDegree G C y≤8 at hh
    have hRcap := stability_cut_cap G R y hy
    rw [hR] at hRcap
    have hs : cutDegree G L y = cutDegree G C y + cutDegree G R y :=
      last_cut_split G L C hC y
    have htotal := degree_split G L y
    change (neighbors G y).card=cutDegree G L y+(D y).card at htotal
    have hdy := hdeg y hyL
    omega
  let boundary (y : Fin 26) : Prop := ∃ i, G.Adj (f i) y
  have hnon : ∀ y∈R, ¬ boundary y → 9≤(D y).card := by
    intro y hy h
    have hzero : cutDegree G C y=0 := by
      apply last_zero_cut G C y
      intro x hx ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact h ⟨i,G.symm ha⟩
    have hr := stability_cut_cap G R y hy
    rw [hR] at hr
    have hs : cutDegree G L y = cutDegree G C y + cutDegree G R y :=
      last_cut_split G L C hC y
    have ht := degree_split G L y
    change (neighbors G y).card=cutDegree G L y+(D y).card at ht
    have hd := hdeg y (Finset.mem_sdiff.mp hy).1
    omega
  by_cases hboundary : ∃ y∈R, boundary y
  · obtain ⟨y,hy,z,hz,w,hw,hyb,hyz,hyw,hzw,s,hsy,t,htw,hsz,htz,hst⟩ :=
      last_alternating_tail R S D boundary hR hS (fun x _ => hD x) hlarge hnon hboundary
    obtain ⟨i,ha⟩ := hyb
    have hsS := (Finset.mem_inter.mp hsy).2
    have htS := (Finset.mem_inter.mp htw).2
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hzL := (Finset.mem_sdiff.mp hz).1
    have hwL := (Finset.mem_sdiff.mp hw).1
    have hys : y≠s := fun h => (Finset.mem_compl.mp hsS) (h ▸ hyL)
    have hyt : y≠t := fun h => (Finset.mem_compl.mp htS) (h ▸ hyL)
    have hzs : z≠s := fun h => (Finset.mem_compl.mp hsS) (h ▸ hzL)
    have hzt : z≠t := fun h => (Finset.mem_compl.mp htS) (h ▸ hzL)
    have hws : w≠s := fun h => (Finset.mem_compl.mp hsS) (h ▸ hwL)
    have hwt : w≠t := fun h => (Finset.mem_compl.mp htS) (h ▸ hwL)
    have hb := (mem_neighbors_iff G y s).mp (Finset.mem_inter.mp hsy).1
    have hd := G.symm ((mem_neighbors_iff G z s).mp (Finset.mem_inter.mp hsz).1)
    have he := (mem_neighbors_iff G z t).mp (Finset.mem_inter.mp htz).1
    have hh := G.symm ((mem_neighbors_iff G w t).mp (Finset.mem_inter.mp htw).1)
    let g : Fin 5 → Fin 26 := ![y,s,z,t,w]
    have hgi : Function.Injective g := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp [g,hyz,hyw,hzw,hys,hyt,hzs,hzt,hws,hwt,hst,
        Ne.symm hyz,Ne.symm hyw,Ne.symm hzw,Ne.symm hys,Ne.symm hyt,Ne.symm hzs,
        Ne.symm hzt,Ne.symm hws,Ne.symm hwt,Ne.symm hst] at h ⊢
    have hdg : ∀ a b, f a≠g b := by
      intro a b
      fin_cases b
      · exact hout y hy a
      · intro h
        change f a = s at h
        exact (Finset.mem_compl.mp hsS) (h ▸ hfin a)
      · exact hout z hz a
      · intro h
        change f a = t at h
        exact (Finset.mem_compl.mp htS) (h ▸ hfin a)
      · exact hout w hw a
    have hj : ∀ a : Fin 5, a.val=0 → G.Adj (f i) (g a) := by
      intro a h
      have ha' : a=0 := Fin.ext h
      subst a
      exact ha
    have htail5 : ∀ a b : Fin 5, a.val+1=b.val → G.Adj (g a) (g b) := by
      intro a b h
      fin_cases a <;> fin_cases b <;> norm_num at h <;> first | exact hb | exact hd | exact he | exact hh
    obtain ⟨v,hv⟩ := layout5 i
    exact exterior_tail_sound G T i f g A ∅ v hf hgi hdg hcycle hj htail5
      (fun a => hdeg _ (hfin a)) (by simp) hv
  · have hR2 : 2≤R.card := by omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<R.card by omega)
    have hE : 0<(R.erase y).card := by rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨z,hz'⟩ := Finset.card_pos.mp hE
    obtain ⟨hzy,hz⟩ := Finset.mem_erase.mp hz'
    let i : Fin 8 := 0
    have hnon' : ∀ y∈R, ¬ boundary y := fun y hy h => hboundary ⟨y,hy,h⟩
    have hxzero : cutDegree G R (f i)=0 := by
      apply last_zero_cut G R (f i)
      intro v hv ha
      exact hnon' v hv ⟨i,ha⟩
    have hxC : f i∈C := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hxcap := stability_cut_cap G C (f i) hxC
    rw [hcc] at hxcap
    have hsplit : cutDegree G L (f i) = cutDegree G C (f i) + cutDegree G R (f i) :=
      last_cut_split G L C hC (f i)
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
    obtain ⟨w,hok⟩ := layout4 i
    have htd : ∀ a∈({1,3} : Finset (Fin 4)), 13≤(neighbors G (g a)).card := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hdeg y hyL
      · exact hdeg z hzL
    exact exterior_tail_sound G T i f g B {1,3} w
      hf hgi hdg hcycle hj htail4 (fun a => hdeg _ (hfin a)) htd hok
#print axioms last_spider_cycle8
end Erdos580
