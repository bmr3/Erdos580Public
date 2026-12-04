import Erdos580.LongCycleCount

namespace Erdos580
open Screening

/-- Reverse the suffix after i. The initial segment is unchanged. -/
def switchIndex {c : Nat} (i j : Fin c) : Fin c :=
  ⟨if j.val ≤ i.val then j.val else c+i.val-j.val,by
    have hj := j.isLt
    have hi := i.isLt
    split <;> omega⟩

theorem switchIndex_injective {c : Nat} (i : Fin c) :
    Function.Injective (switchIndex i) := by
  intro j l he
  have h := congrArg (fun x : Fin c => x.val) he
  change (if j.val ≤ i.val then j.val else c+i.val-j.val) =
    (if l.val ≤ i.val then l.val else c+i.val-l.val) at h
  have hj := j.isLt
  have hl := l.isLt
  have hi := i.isLt
  apply Fin.ext
  by_cases hj' : j.val ≤ i.val <;> by_cases hl' : l.val ≤ i.val <;>
    simp only [hj',hl',if_true,if_false] at h <;> omega

/-- A pair of crossed endpoint edges closes a spanning cycle of the
path, with an explicitly injective suffix reversal. -/
theorem crossed_edges_close_cycle {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : PathSequence G z)
    (i j : Fin c) (hij : i.val+1=j.val)
    (h1 : G.Adj (z ⟨c-1,by omega⟩) (z i))
    (h2 : G.Adj (z ⟨0,hc⟩) (z j)) :
    ∃ q : Fin c → V, CycleSequence G hc q := by
  let q := z ∘ switchIndex i
  refine ⟨q,⟨hz.1.comp (switchIndex_injective i),?_⟩,?_⟩
  · intro u v huv
    have hu := u.isLt
    have hv := v.isLt
    have hi := i.isLt
    have hj := j.isLt
    change G.Adj (z (switchIndex i u)) (z (switchIndex i v))
    by_cases hu' : u.val ≤ i.val
    · by_cases hv' : v.val ≤ i.val
      · apply hz.2
        change (if u.val ≤ i.val then u.val else c+i.val-u.val)+1 =
          (if v.val ≤ i.val then v.val else c+i.val-v.val)
        simpa only [hu',hv',if_true] using huv
      · have he : switchIndex i u = i := by
          apply Fin.ext
          change (if u.val ≤ i.val then u.val else c+i.val-u.val)=i.val
          simp only [hu',if_true]
          omega
        have hf : switchIndex i v = (⟨c-1,by omega⟩ : Fin c) := by
          apply Fin.ext
          change (if v.val ≤ i.val then v.val else c+i.val-v.val)=c-1
          simp only [hv',if_false]
          omega
        rw [he,hf]
        exact G.symm h1
    · have hv' : ¬ (v.val ≤ i.val) := by omega
      apply G.symm
      apply hz.2
      change (if v.val ≤ i.val then v.val else c+i.val-v.val)+1 =
        (if u.val ≤ i.val then u.val else c+i.val-u.val)
      simp only [hu',hv',if_false]
      omega
  · have he : switchIndex i (⟨0,hc⟩ : Fin c)=⟨0,hc⟩ := by
      apply Fin.ext
      change (if 0 ≤ i.val then 0 else c+i.val-0)=0
      simp
    have hf : switchIndex i (⟨c-1,by omega⟩ : Fin c)=j := by
      apply Fin.ext
      change (if c-1 ≤ i.val then c-1 else c+i.val-(c-1))=j.val
      have hj := j.isLt
      have hn : ¬ (c-1 ≤ i.val) := by omega
      simp only [hn,if_false]
      omega
    change G.Adj (z (switchIndex i ⟨c-1,by omega⟩)) (z (switchIndex i ⟨0,hc⟩))
    rw [he,hf]
    exact G.symm h2

/-- If no cycle spans this path, its two endpoint neighborhoods on
the path occupy at most c-1 slots in total. -/
theorem path_internal_endpoint_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c : Nat} (hc : 0<c) (z : Fin c → V)
    (hz : PathSequence G z)
    (hno : ¬ ∃ q : Fin c → V, CycleSequence G hc q) :
    ((neighbors G (z ⟨0,hc⟩)) ∩ (Finset.univ.image z)).card+
    ((neighbors G (z ⟨c-1,by omega⟩)) ∩ (Finset.univ.image z)).card ≤ c-1 := by
  classical
  let first : Fin c := ⟨0,hc⟩
  let last : Fin c := ⟨c-1,by omega⟩
  let A := Finset.univ.filter (fun i : Fin c => G.Adj (z first) (z i))
  let B := Finset.univ.filter (fun i : Fin c => G.Adj (z last) (z i))
  let C := A.image (cyclePred hc)
  have hpred (j : Fin c) (hj : j.val≠0) : (cyclePred hc j).val+1=j.val := by
    have hj' := j.isLt
    change (if (c-1)+j.val<c then (c-1)+j.val else (c-1)+j.val-c)+1=j.val
    have h : ¬ (c-1)+j.val<c := by omega
    simp only [h,if_false]
    omega
  have hd : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro i hiB hiC
    obtain ⟨j,hjA,he⟩ := Finset.mem_image.mp hiC
    have hj0 : j.val≠0 := by
      intro h
      have h' : j=first := Fin.ext h
      exact ((Finset.mem_filter.mp hjA).2).ne (congrArg z h'.symm)
    have hij := hpred j hj0
    rw [he] at hij
    exact hno (crossed_edges_close_cycle G hc z hz i j hij
      (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hjA).2)
  have hnotB : last∉B := fun h => ((Finset.mem_filter.mp h).2).ne rfl
  have hnotC : last∉C := by
    intro h
    obtain ⟨j,hjA,he⟩ := Finset.mem_image.mp h
    have hj0 : j.val≠0 := by
      intro h
      have h' : j=first := Fin.ext h
      exact ((Finset.mem_filter.mp hjA).2).ne (congrArg z h'.symm)
    have hh := hpred j hj0
    rw [he] at hh
    change c-1+1=j.val at hh
    have hj := j.isLt
    omega
  have hsub : B∪C ⊆ (Finset.univ : Finset (Fin c)).erase last := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hi with h | h
    · exact hnotB h
    · exact hnotC h
  have hs := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ last),Finset.card_univ,Fintype.card_fin] at hs
  have hu := Finset.card_union_add_card_inter B C
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty,
    Finset.card_image_of_injective _ (cyclePred_injective hc)] at hu
  have hImage (a : Fin c) :
      ((Finset.univ.filter (fun i : Fin c => G.Adj (z a) (z i))).image z) =
      neighbors G (z a) ∩ Finset.univ.image z := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
      subst x
      exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G _ _).mpr (Finset.mem_filter.mp hi).2,
        Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    · intro hx
      obtain ⟨hn,hp⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hp
      subst x
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(mem_neighbors_iff G _ _).mp hn⟩,rfl⟩
  have ha : A.card=(neighbors G (z first) ∩ Finset.univ.image z).card := by
    rw [← hImage first,Finset.card_image_of_injective _ hz.1]
  have hb : B.card=(neighbors G (z last) ∩ Finset.univ.image z).card := by
    rw [← hImage last,Finset.card_image_of_injective _ hz.1]
  change (neighbors G (z first) ∩ Finset.univ.image z).card+
    (neighbors G (z last) ∩ Finset.univ.image z).card ≤ c-1
  omega

/-- A common exterior neighbor of both endpoints closes a cycle
with one more vertex than the path. -/
theorem common_end_neighbor_cycle {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : PathSequence G z)
    (w : V) (hf : ∀ i, z i≠w)
    (h1 : G.Adj (z ⟨0,hc⟩) w)
    (h2 : G.Adj (z ⟨c-1,by omega⟩) w) :
    ∃ q : Fin (c+1) → V, CycleSequence G (by omega) q := by
  obtain ⟨q,hq,hkeep,hend⟩ := pathSequence_append_keep G hc z hz w hf h2
  refine ⟨q,hq,?_⟩
  have h0 : (⟨0,by omega⟩ : Fin (c+1))=Fin.castSucc (⟨0,hc⟩ : Fin c) := Fin.ext rfl
  have hlast : (⟨c+1-1,by omega⟩ : Fin (c+1))=Fin.last c := by
    apply Fin.ext
    change c+1-1=c
    omega
  rw [h0,hlast,hend,hkeep]
  exact G.symm h1

/-- The final contradiction for a path with high endpoints of order
c=t-2. Two outside low-neighbor sets must intersect, while a common
neighbor would give the already excluded (t-1)-cycle. -/
theorem no_high_high_core_normalized {k c : Nat}
    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hc : 0<c) (hck : c+2 ≤ k)
    (hmax : ¬ ∃ p : Fin (c+3) → Fin (2*k), PathSequence G p)
    (z : Fin c → Fin (2*k)) (hz : PathSequence G z)
    (hfirst : z ⟨0,hc⟩ ∈ high G k)
    (hlast : z ⟨c-1,by omega⟩ ∈ high G k) : False := by
  classical
  let P := (Finset.univ : Finset (Fin c)).image z
  let L := high G k
  let S := Lᶜ
  let f : Fin c := ⟨0,hc⟩
  let l : Fin c := ⟨c-1,by omega⟩
  let U := neighbors G (z f) \ P
  let W := neighbors G (z l) \ P
  have hno0 : ¬ ∃ q : Fin c → Fin (2*k), CycleSequence G hc q := by
    rintro ⟨q,hq⟩
    exact no_cycle_two_short G hL hind hc hck hmax q hq
  have hno1 : ¬ ∃ q : Fin (c+1) → Fin (2*k), CycleSequence G (by omega) q := by
    rintro ⟨q,hq⟩
    exact no_cycle_one_short G hL hind (by omega) hck hmax q hq
  have hsum := path_internal_endpoint_sum G hc z hz hno0
  have h1 := Finset.card_sdiff_add_card_inter (neighbors G (z f)) P
  have h2 := Finset.card_sdiff_add_card_inter (neighbors G (z l)) P
  have hd1 : k ≤ (neighbors G (z f)).card := (mem_high_iff G k _).mp hfirst
  have hd2 : k ≤ (neighbors G (z l)).card := (mem_high_iff G k _).mp hlast
  change (neighbors G (z f) ∩ P).card+(neighbors G (z l) ∩ P).card ≤ c-1 at hsum
  have hlrg : k<U.card+W.card := by
    change k<(neighbors G (z f) \ P).card+(neighbors G (z l) \ P).card
    omega
  have hS : S.card=k := by
    dsimp [S]
    rw [Finset.card_compl,Fintype.card_fin]
    change L.card=k at hL
    omega
  have hfresh (w : Fin (2*k)) (hw : w∉P) : ∀ i, z i≠w :=
    fun i he => hw (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  -- Either orientation of the core, extended to a high vertex,
  -- would have c+1 high-ended vertices and admit two more extensions.
  have hnoextend (p : Fin c → Fin (2*k)) (hp : PathSequence G p)
      (hstart : p ⟨0,hc⟩ ∈ L) (w : Fin (2*k)) (hw : w∈L)
      (hf : ∀ i, p i≠w) (ha : G.Adj (p ⟨c-1,by omega⟩) w) : False := by
    obtain ⟨q,hq,hkeep,hend⟩ := pathSequence_append_keep G hc p hp w hf ha
    have h0 : (⟨0,by omega⟩ : Fin (c+1))=Fin.castSucc (⟨0,hc⟩ : Fin c) := Fin.ext rfl
    have he : (⟨c+1-1,by omega⟩ : Fin (c+1))=Fin.last c := by
      apply Fin.ext
      change c+1-1=c
      omega
    have hleft : c+1+1 ≤ (neighbors G (q ⟨0,by omega⟩)).card := by
      rw [h0,hkeep]
      exact hck.trans ((mem_high_iff G k _).mp hstart)
    have hright : c+1 ≤ (neighbors G (q ⟨c+1-1,by omega⟩)).card := by
      rw [he,hend]
      exact (show c+1 ≤ k by omega).trans ((mem_high_iff G k _).mp hw)
    exact hmax (high_high_path_extend_twice G (by omega) q hq hleft hright)
  have hW : W ⊆ S := by
    intro w hw
    obtain ⟨hn,hout⟩ := Finset.mem_sdiff.mp hw
    apply Finset.mem_compl.mpr
    intro hwL
    exact hnoextend z hz hfirst w hwL (hfresh w hout) ((mem_neighbors_iff G _ _).mp hn)
  have hU : U ⊆ S := by
    intro w hw
    obtain ⟨hn,hout⟩ := Finset.mem_sdiff.mp hw
    apply Finset.mem_compl.mpr
    intro hwL
    let p := z ∘ reverseIndex
    have h0 : reverseIndex (⟨0,hc⟩ : Fin c)=l := by
      apply Fin.ext
      change c-1-0=c-1
      omega
    have he : reverseIndex (⟨c-1,by omega⟩ : Fin c)=f := by
      apply Fin.ext
      change c-1-(c-1)=0
      omega
    have hstart : p ⟨0,hc⟩ ∈ L := by
      change z (reverseIndex ⟨0,hc⟩) ∈ L
      rw [h0]
      exact hlast
    have hadj : G.Adj (p ⟨c-1,by omega⟩) w := by
      change G.Adj (z (reverseIndex ⟨c-1,by omega⟩)) w
      rw [he]
      exact (mem_neighbors_iff G _ _).mp hn
    exact hnoextend p (pathSequence_reverse G z hz) hstart w hwL
      (fun i => hfresh w hout (reverseIndex i)) hadj
  obtain ⟨w,hwU,hwW⟩ := common_neighbor U W S hU hW (by omega)
  exact hno1 (common_end_neighbor_cycle G hc z hz w
    (hfresh w (Finset.mem_sdiff.mp hwU).2)
    ((mem_neighbors_iff G _ _).mp (Finset.mem_sdiff.mp hwU).1)
    ((mem_neighbors_iff G _ _).mp (Finset.mem_sdiff.mp hwW).1))

#print axioms crossed_edges_close_cycle
#print axioms path_internal_endpoint_sum
#print axioms no_high_high_core_normalized

/-- Removing both low endpoints of a maximal path gives the
high-high core already ruled out above. This argument also covers
a three-vertex maximal path (its core has one vertex). -/
theorem no_maximal_normalized_path {k t : Nat}
    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (ht : 2 ≤ t) (htk : t ≤ k)
    (hmax : ¬ ∃ p : Fin (t+1) → Fin (2*k), PathSequence G p)
    (z : Fin t → Fin (2*k)) (hz : PathSequence G z) : False := by
  classical
  by_cases htwo : t=2
  · subst t
    obtain ⟨hl,hr⟩ := maximal_path_low_ends G (by decide : 0<2) hmax z hz
    have he : (⟨2-1,by decide⟩ : Fin 2) = ⟨1,by decide⟩ := Fin.ext rfl
    rw [he] at hr
    have h0 : z ⟨0,by decide⟩ ∉ high G k := by
      intro h
      have hh := (mem_high_iff G k _).mp h
      omega
    have h1 : z ⟨1,by decide⟩ ∉ high G k := by
      intro h
      have hh := (mem_high_iff G k _).mp h
      omega
    exact hind _ _ h0 h1 (hz.2 ⟨0,by decide⟩ ⟨1,by decide⟩ rfl)
  · obtain ⟨c,hc,he⟩ : ∃ c : Nat, 0<c ∧ t=c+2 := ⟨t-2,by omega,by omega⟩
    subst t
    obtain ⟨hl,hr⟩ := maximal_path_low_ends G (by omega : 0<c+2) hmax z hz
    have hlow0 : z ⟨0,by omega⟩ ∉ high G k := by
      intro h
      have hh := (mem_high_iff G k _).mp h
      omega
    have hlow1 : z ⟨c+1,by omega⟩ ∉ high G k := by
      intro h
      have he' : (⟨c+2-1,by omega⟩ : Fin (c+2)) = ⟨c+1,by omega⟩ := by
        apply Fin.ext
        change c+2-1=c+1
        omega
      rw [he'] at hr
      have hh := (mem_high_iff G k _).mp h
      omega
    let ix : Fin c → Fin (c+2) := fun i => ⟨i.val+1,by have hi := i.isLt; omega⟩
    let p := z ∘ ix
    have hi : Function.Injective ix := by
      intro i j h
      have hh := congrArg (fun a : Fin (c+2) => a.val) h
      change i.val+1=j.val+1 at hh
      exact Fin.ext (by omega)
    have hp : PathSequence G p := by
      refine ⟨hz.1.comp hi,?_⟩
      intro i j hij
      apply hz.2
      change i.val+1+1=j.val+1
      omega
    have hfirst : p ⟨0,hc⟩ ∈ high G k := by
      by_contra hn
      have ha : G.Adj (z ⟨0,by omega⟩) (p ⟨0,hc⟩) :=
        hz.2 ⟨0,by omega⟩ (ix ⟨0,hc⟩) rfl
      exact hind _ _ hlow0 hn ha
    have hlast : p ⟨c-1,by omega⟩ ∈ high G k := by
      by_contra hn
      have ha : G.Adj (p ⟨c-1,by omega⟩) (z ⟨c+1,by omega⟩) := by
        apply hz.2
        change c-1+1+1=c+1
        omega
      exact hind _ _ hn hlow1 ha
    exact no_high_high_core_normalized G hL hind hc htk hmax p hp hfirst hlast

/-- Unconditional long-path theorem for the normalized hosts used
in Target27. The proof uses no enumeration of hosts, no certificates,
and no additional equality or density premises. -/
theorem normalized_long_path {k : Nat} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y) :
    ∃ z : Fin (k+1) → Fin (2*k), PathSequence G z := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(high G k).card by omega)
  let p : Fin 1 → Fin (2*k) := fun _ => v
  have hp : PathSequence G p := by
    refine ⟨fun i j _ => Subsingleton.elim i j,?_⟩
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    omega
  have h2 := pathSequence_extend_of_degree G (by decide : 0<1) p hp
    (hk.trans ((mem_high_iff G k v).mp hv))
  by_cases h1 : k=1
  · subst k
    exact h2
  by_contra hno
  let A := (Finset.range (k+1)).filter
    (fun t => ∃ z : Fin t → Fin (2*k), PathSequence G z)
  have h2A : 2 ∈ A := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),h2⟩
  have hA : A.Nonempty := ⟨2,h2A⟩
  let t := A.max' hA
  have htA : t ∈ A := Finset.max'_mem A hA
  have ht2 : 2 ≤ t := Finset.le_max' A 2 h2A
  obtain ⟨htk,⟨z,hz⟩⟩ := Finset.mem_filter.mp htA
  have htk' : t ≤ k := by
    have hh := Finset.mem_range.mp htk
    omega
  have hmax : ¬ ∃ z : Fin (t+1) → Fin (2*k), PathSequence G z := by
    intro h
    by_cases he : t+1 ≤ k
    · have hm : t+1∈A := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),h⟩
      have hh : t+1 ≤ t := Finset.le_max' A (t+1) hm
      omega
    · have heq : t+1=k+1 := by omega
      rw [heq] at h
      exact hno h
  exact no_maximal_normalized_path G hL hind ht2 htk' hmax z hz

/-- Every checked path-like representative is present in a normalized
host, without assuming a supplied long path. -/
theorem Screening.normalized_pathShape_contains {k : Nat} (hk : 1 ≤ k)
    (es : Edges) (r : Option (PathRow k))
    (h : PathShapeOK es r) (hshape : pathLikeShape k es = true)
    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y) :
    Contains G (GraphConnection.pattern k es) := by
  obtain ⟨z,hz⟩ := normalized_long_path hk G hL hind
  exact pathShape_sound es r h hshape G hind z hz

#print axioms no_maximal_normalized_path
#print axioms normalized_long_path
#print axioms Screening.normalized_pathShape_contains

end Erdos580
