import Erdos580.LongCycle

namespace Erdos580

/-- The predecessor map of a cyclic order is a permutation. -/
def cyclePred {c : Nat} (hc : 0<c) (a : Fin c) : Fin c :=
  cycleShift ⟨c-1,by omega⟩ a

theorem cyclePred_injective {c : Nat} (hc : 0<c) :
    Function.Injective (cyclePred hc) :=
  cycleShift_injective _

theorem cycleShift_last {c : Nat} (hc : 0<c) (a : Fin c) :
    cycleShift a ⟨c-1,by omega⟩ = cyclePred hc a := by
  apply Fin.ext
  change (if a.val+(c-1)<c then a.val+(c-1) else a.val+(c-1)-c) =
    (if (c-1)+a.val<c then (c-1)+a.val else (c-1)+a.val-c)
  rw [Nat.add_comm a.val (c-1)]

/-- Insert an outside vertex between a cycle vertex and its predecessor. -/
theorem cycle_insert_pred {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (a : Fin c) (b : V) (hf : ∀ i, z i≠b)
    (ha : G.Adj (z a) b) (hp : G.Adj (z (cyclePred hc a)) b) :
    ∃ y : Fin (c+1) → V, CycleSequence G (by omega) y := by
  let q := (z ∘ cycleShift a) ∘ reverseIndex
  have hq : PathSequence G q :=
    pathSequence_reverse G _ (cycleSequence_rotate G hc z hz a).1
  have hlast : q ⟨c-1,by omega⟩=z a := by
    have h0 : reverseIndex (⟨c-1,by omega⟩ : Fin c)=⟨0,hc⟩ := by
      apply Fin.ext
      change c-1-(c-1)=0
      omega
    change z (cycleShift a (reverseIndex ⟨c-1,by omega⟩))=z a
    rw [h0,cycleShift_zero a hc]
  have hfirst : q ⟨0,hc⟩=z (cyclePred hc a) := by
    have h0 : reverseIndex (⟨0,hc⟩ : Fin c)=⟨c-1,by omega⟩ := by
      apply Fin.ext
      change c-1-0=c-1
      omega
    change z (cycleShift a (reverseIndex ⟨0,hc⟩))=z (cyclePred hc a)
    rw [h0,cycleShift_last hc a]
  obtain ⟨y,hy,hkeep,hyend⟩ := pathSequence_append_keep G hc q hq b
    (fun i => hf (cycleShift a (reverseIndex i))) (by rwa [hlast])
  refine ⟨y,hy,?_⟩
  have h0 : (⟨0,by omega⟩ : Fin (c+1))=Fin.castSucc (⟨0,hc⟩ : Fin c) := Fin.ext rfl
  have h1 : (⟨c+1-1,by omega⟩ : Fin (c+1))=Fin.last c := by
    apply Fin.ext
    change c+1-1=c
    omega
  rw [h0,h1,hyend,hkeep,hfirst]
  exact G.symm hp

/-- A three-edge exterior chain produces a path on c+3 vertices. -/
theorem cycle_append_three_outside {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (a : Fin c) (u v w : V)
    (hu : ∀ i, z i≠u) (hv : ∀ i, z i≠v) (hw : ∀ i, z i≠w)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (ha : G.Adj (z a) u) (hab : G.Adj u v) (hbc : G.Adj v w) :
    ∃ y : Fin (c+3) → V, PathSequence G y := by
  classical
  obtain ⟨p,hp,hlast,hrange⟩ := cycle_append_outside G hc z hz a u hu ha
  have hfresh (x : V) (hx : ∀ i, z i≠x) (hux : u≠x) : ∀ i, p i≠x := by
    intro i he
    by_cases h : p i=u
    · exact hux (h.symm.trans he)
    · obtain ⟨j,hj⟩ := hrange i h
      exact hx j (hj.symm.trans he)
  have h1 : (⟨c+1-1,by omega⟩ : Fin (c+1))=Fin.last c := by
    apply Fin.ext
    change c+1-1=c
    omega
  obtain ⟨q,hq,hkeep,hend⟩ := pathSequence_append_keep G (by omega) p hp v
    (hfresh v hv huv) (by rw [h1,hlast]; exact hab)
  have hqfresh : ∀ i, q i≠w := by
    intro i he
    by_cases hi : i.val<c+1
    · let j : Fin (c+1) := ⟨i.val,hi⟩
      have hj : i=Fin.castSucc j := Fin.ext rfl
      rw [hj,hkeep] at he
      exact hfresh w hw huw j he
    · have hj : i=Fin.last (c+1) := by
        apply Fin.ext
        change i.val=c+1
        have hh := i.isLt
        omega
      rw [hj,hend] at he
      exact hvw he
  have h2 : (⟨c+2-1,by omega⟩ : Fin (c+2))=Fin.last (c+1) := by
    apply Fin.ext
    change c+2-1=c+1
    omega
  exact pathSequence_extend G (by omega) q hq w hqfresh
    (by rw [h2,hend]; exact hbc)

/-- No outside vertex can touch two consecutive cycle vertices if
a cycle one longer is forbidden. Count its neighbors on the cycle
by the disjoint predecessor image. -/
theorem cycle_neighbor_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c : Nat} (hc : 0<c) (z : Fin c → V)
    (hz : CycleSequence G hc z) (b : V) (hf : ∀ i, z i≠b)
    (hno : ¬ ∃ y : Fin (c+1) → V, CycleSequence G (by omega) y) :
    2*((neighbors G b) ∩ (Finset.univ.image z)).card ≤ c := by
  classical
  let A := Finset.univ.filter (fun i : Fin c => G.Adj b (z i))
  let B := A.image (cyclePred hc)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hxB
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hxA).2
    rw [← he] at h2
    exact hno (cycle_insert_pred G hc z hz a b hf (G.symm h1) (G.symm h2))
  have hcard : B.card=A.card :=
    Finset.card_image_of_injective _ (cyclePred_injective hc)
  have hsum := Finset.card_union_add_card_inter A B
  have hi : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd
  rw [hi,Finset.card_empty,hcard] at hsum
  have hbound := Finset.card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at hbound
  have hI : A.image z = (neighbors G b) ∩ (Finset.univ.image z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
      subst x
      exact Finset.mem_inter.mpr
        ⟨(mem_neighbors_iff G b _).mpr (Finset.mem_filter.mp hi).2,
          Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    · intro hx
      obtain ⟨hn,hp⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hp
      subst x
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(mem_neighbors_iff G b _).mp hn⟩,rfl⟩
  rw [← hI,Finset.card_image_of_injective _ hz.1.1]
  omega

/-- A cycle of order t-2 is impossible in a normalized host when
no path of order t+1 exists. Unlike the general theorem, we have
two high vertices outside the cycle, so their disjoint exterior
neighbor sets each consume more than half of the entire low side. -/
theorem no_cycle_two_short {k c : Nat}
    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hc : 0<c) (hck : c+2≤k)
    (hmax : ¬ ∃ p : Fin (c+3) → Fin (2*k), PathSequence G p)
    (z : Fin c → Fin (2*k)) (hz : CycleSequence G hc z) : False := by
  classical
  let P := (Finset.univ : Finset (Fin c)).image z
  let L := high G k
  let S := Lᶜ
  let R := L \ P
  have hp : P.card=c := by
    rw [Finset.card_image_of_injective _ hz.1.1,Finset.card_univ,Fintype.card_fin]
  have hR : 2≤R.card := by
    have hs := Finset.card_sdiff_add_card_inter L P
    have hi : (L ∩ P).card≤P.card := Finset.card_le_card Finset.inter_subset_right
    change L.card=k at hL
    change 2≤(L \ P).card
    omega
  obtain ⟨b,hbR⟩ := Finset.card_pos.mp (show 0<R.card by omega)
  have hR' : 0<(R.erase b).card := by
    rw [Finset.card_erase_of_mem hbR]
    omega
  obtain ⟨d,hdR'⟩ := Finset.card_pos.mp hR'
  obtain ⟨hdb,hdR⟩ := Finset.mem_erase.mp hdR'
  have hb := (Finset.mem_sdiff.mp hbR).1
  have hd := (Finset.mem_sdiff.mp hdR).1
  have hout (x : Fin (2*k)) (hx : x∈R) : ∀ i, z i≠x := by
    intro i he
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  have hnoc : ¬ ∃ y : Fin (c+1) → Fin (2*k), CycleSequence G (by omega) y := by
    rintro ⟨y,hy⟩
    exact no_cycle_one_short G hL hind (by omega) hck hmax y hy
  let W (x : Fin (2*k)) := neighbors G x \ P
  have hlarge (x : Fin (2*k)) (hx : x∈R) : k < 2*(W x).card := by
    have hh := cycle_neighbor_half G hc z hz x (hout x hx) hnoc
    have hs := Finset.card_sdiff_add_card_inter (neighbors G x) P
    have hd' : k≤(neighbors G x).card :=
      (mem_high_iff G k x).mp (Finset.mem_sdiff.mp hx).1
    change 2*((neighbors G x) ∩ P).card≤c at hh
    change k<2*(neighbors G x \ P).card
    omega
  have hsub (x : Fin (2*k)) (hx : x∈R) : W x ⊆ S := by
    intro y hy
    obtain ⟨hyn,hyp⟩ := Finset.mem_sdiff.mp hy
    apply Finset.mem_compl.mpr
    intro hyL
    have hyR : y∈R := Finset.mem_sdiff.mpr ⟨hyL,hyp⟩
    exact outside_high_independent_two_short G hind hc hck hmax z hz x y
      (Finset.mem_sdiff.mp hx).1 hyL (hout x hx) (hout y hyR)
      ((mem_neighbors_iff G x y).mp hyn)
  have hS : S.card=k := by
    dsimp [S]
    rw [Finset.card_compl,Fintype.card_fin]
    change L.card=k at hL
    omega
  obtain ⟨w,hwB,hwD⟩ := common_neighbor (W b) (W d) S
    (hsub b hbR) (hsub d hdR) (by
      have h1 := hlarge b hbR
      have h2 := hlarge d hdR
      omega)
  have hbW := (mem_neighbors_iff G b w).mp (Finset.mem_sdiff.mp hwB).1
  have hdW := (mem_neighbors_iff G d w).mp (Finset.mem_sdiff.mp hwD).1
  have hwout : ∀ i, z i≠w := by
    intro i he
    exact (Finset.mem_sdiff.mp hwB).2
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  obtain ⟨a,ha⟩ := outside_high_touches_cycle_two_short G hind hc hck hmax z hz b hb (hout b hbR)
  exact hmax (cycle_append_three_outside G hc z hz a b w d
    (hout b hbR) hwout (hout d hdR) hbW.ne hdb.symm hdW.ne.symm
    ha hbW (G.symm hdW))

#print axioms cycle_insert_pred
#print axioms cycle_neighbor_half
#print axioms no_cycle_two_short
end Erdos580
