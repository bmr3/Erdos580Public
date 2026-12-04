import Erdos580.LongPathFinish
import Erdos580.RefinedPeeling

namespace Erdos580
open Screening
open scoped BigOperators

/-- No cycle has more than r vertices. The positivity proof is
quantified to avoid dependent-index transport problems. -/
def CircumferenceLE {V : Type*} (G : SimpleGraph V) (r : Nat) : Prop :=
  ∀ c : Nat, ∀ hc : 0 < c, r < c →
    ¬ ∃ p : Fin c → V, CycleSequence G hc p

/-- Reverse the initial segment of a path, leaving its suffix fixed. -/
def woodallFlip {t : Nat} (i j : Fin t) : Fin t :=
  ⟨if j.val ≤ i.val then i.val-j.val else j.val,by
    have hi := i.isLt
    have hj := j.isLt
    split <;> omega⟩

theorem woodallFlip_injective {t : Nat} (i : Fin t) :
    Function.Injective (woodallFlip i) := by
  intro u v h
  have hh := congrArg (fun x : Fin t => x.val) h
  change (if u.val ≤ i.val then i.val-u.val else u.val) =
    (if v.val ≤ i.val then i.val-v.val else v.val) at hh
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  by_cases hu' : u.val ≤ i.val <;> by_cases hv' : v.val ≤ i.val <;>
    simp only [hu',hv',if_true,if_false] at hh <;> omega

theorem woodall_rotate_path {V : Type*} (G : SimpleGraph V)
    {t : Nat} (ht : 0<t) (z : Fin t → V) (hz : PathSequence G z)
    (i j : Fin t) (hij : i.val+1=j.val)
    (ha : G.Adj (z ⟨0,ht⟩) (z j)) :
    PathSequence G (z ∘ woodallFlip i) := by
  refine ⟨hz.1.comp (woodallFlip_injective i),?_⟩
  intro u v huv
  change G.Adj (z (woodallFlip i u)) (z (woodallFlip i v))
  by_cases hu : u.val ≤ i.val
  · by_cases hv : v.val ≤ i.val
    · apply G.symm
      apply hz.2
      change (if v.val ≤ i.val then i.val-v.val else v.val)+1 =
        (if u.val ≤ i.val then i.val-u.val else u.val)
      simp only [hu,hv,if_true]
      omega
    · have he : woodallFlip i u = ⟨0,ht⟩ := by
        apply Fin.ext
        change (if u.val ≤ i.val then i.val-u.val else u.val)=0
        simp only [hu,if_true]
        omega
      have hf : woodallFlip i v = j := by
        apply Fin.ext
        change (if v.val ≤ i.val then i.val-v.val else v.val)=j.val
        simp only [hv,if_false]
        omega
      rw [he,hf]
      exact ha
  · have hv : ¬ v.val ≤ i.val := by omega
    apply hz.2
    change (if u.val ≤ i.val then i.val-u.val else u.val)+1 =
      (if v.val ≤ i.val then i.val-v.val else v.val)
    simpa only [hu,hv,if_false] using huv

theorem woodallFlip_first {t : Nat} (ht : 0<t) (i : Fin t) :
    woodallFlip i ⟨0,ht⟩ = i := by
  apply Fin.ext
  change (if 0 ≤ i.val then i.val-0 else 0)=i.val
  simp

theorem woodall_pred_step {t : Nat} (ht : 0<t) (j : Fin t) (hj : j.val ≠ 0) :
    (cyclePred ht j).val+1=j.val := by
  have hj' := j.isLt
  change (if (t-1)+j.val<t then (t-1)+j.val else (t-1)+j.val-t)+1=j.val
  have h : ¬ (t-1)+j.val<t := by omega
  simp only [h,if_false]
  omega

/-- All neighbors within A of the first vertex of a longest path
in A occur on the path. -/
theorem woodall_endpoint_covered {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) {t : Nat} (ht : 0<t)
    (z : Fin t → V) (hz : PathSequence G z) (hin : ∀ i, z i ∈ A)
    (hmax : ¬ ∃ p : Fin (t+1) → V, PathSequence G p ∧ ∀ i, p i ∈ A) :
    neighbors G (z ⟨0,ht⟩) ∩ A ⊆ Finset.univ.image z := by
  classical
  intro w hw
  obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hw
  by_contra hout
  let q := z ∘ reverseIndex
  have he : reverseIndex (⟨t-1,by omega⟩ : Fin t) = ⟨0,ht⟩ := by
    apply Fin.ext
    change t-1-(t-1)=0
    omega
  have hq : PathSequence G q := pathSequence_reverse G z hz
  have hf : ∀ i, q i ≠ w := fun i h =>
    hout (Finset.mem_image.mpr ⟨reverseIndex i,Finset.mem_univ _,h⟩)
  have hadj : G.Adj (q ⟨t-1,by omega⟩) w := by
    change G.Adj (z (reverseIndex ⟨t-1,by omega⟩)) w
    rw [he]
    exact (mem_neighbors_iff G _ _).mp hn
  obtain ⟨p,hp,hkeep,hlast⟩ := pathSequence_append_keep G ht q hq w hf hadj
  apply hmax
  refine ⟨p,hp,?_⟩
  intro i
  by_cases hi : i.val<t
  · let j : Fin t := ⟨i.val,hi⟩
    have h' : i = Fin.castSucc j := Fin.ext rfl
    rw [h',hkeep]
    exact hin (reverseIndex j)
  · have h' : i = Fin.last t := by
      apply Fin.ext
      have hi' := i.isLt
      change i.val=t
      omega
    rw [h',hlast]
    exact ha

/-- A chord from the initial vertex to j closes the prefix of
length j+1. Thus every such neighbor occurs before index r. -/
theorem woodall_chord_near {V : Type*} (G : SimpleGraph V)
    (r : Nat) (hfree : CircumferenceLE G r) {t : Nat} (ht : 0<t)
    (z : Fin t → V) (hz : PathSequence G z) (j : Fin t)
    (ha : G.Adj (z ⟨0,ht⟩) (z j)) : j.val < r := by
  by_contra h
  have hle : j.val+1 ≤ t := by have hj := j.isLt; omega
  let q := z ∘ Fin.castLE hle
  have hq : PathSequence G q := pathSequence_prefix G hle z hz
  apply hfree (j.val+1) (by omega) (by omega)
  refine ⟨q,hq,?_⟩
  have he : Fin.castLE hle (⟨j.val+1-1,by omega⟩ : Fin (j.val+1)) = j := by
    apply Fin.ext
    change j.val+1-1=j.val
    omega
  change G.Adj (z (Fin.castLE hle ⟨j.val+1-1,by omega⟩)) (z ⟨0,ht⟩)
  rw [he]
  exact G.symm ha

/-- Two crossed chords close a prefix. All rotated endpoint neighbors
therefore lie in the first r vertices when the circumference is at most r. -/
theorem woodall_cross_near {V : Type*} (G : SimpleGraph V)
    (r : Nat) (hfree : CircumferenceLE G r) {t : Nat} (ht : 0<t)
    (z : Fin t → V) (hz : PathSequence G z) (i j v : Fin t)
    (hij : i.val+1=j.val)
    (ha : G.Adj (z ⟨0,ht⟩) (z j)) (hb : G.Adj (z i) (z v)) :
    v.val < r := by
  by_contra h
  have hjr := woodall_chord_near G r hfree ht z hz j ha
  have hv := v.isLt
  have hle : v.val+1 ≤ t := by omega
  have hjv : j.val < v.val+1 := by omega
  have hiv : i.val < v.val+1 := by omega
  let q := z ∘ Fin.castLE hle
  have hq : PathSequence G q := pathSequence_prefix G hle z hz
  let i' : Fin (v.val+1) := ⟨i.val,hiv⟩
  let j' : Fin (v.val+1) := ⟨j.val,hjv⟩
  have he : Fin.castLE hle (⟨v.val+1-1,by omega⟩ : Fin (v.val+1)) = v := by
    apply Fin.ext
    change v.val+1-1=v.val
    omega
  have hb' : G.Adj (q ⟨v.val+1-1,by omega⟩) (q i') := by
    change G.Adj (z (Fin.castLE hle ⟨v.val+1-1,by omega⟩)) (z i)
    rw [he]
    exact G.symm hb
  have ha' : G.Adj (q ⟨0,by omega⟩) (q j') := ha
  exact hfree (v.val+1) (by omega) (by omega)
    (crossed_edges_close_cycle G (by omega) q hq i' j' hij hb' ha')

/-- Choose a longest path in A whose first vertex has maximum degree
within A among all endpoints of paths of that length. -/
theorem woodall_maximal_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (hA : A.Nonempty) :
    ∃ (t : Nat) (ht : 0<t) (z : Fin t → V),
      PathSequence G z ∧ (∀ i, z i ∈ A) ∧
      (¬ ∃ p : Fin (t+1) → V, PathSequence G p ∧ ∀ i, p i ∈ A) ∧
      (∀ p : Fin t → V, PathSequence G p → (∀ i, p i ∈ A) →
        cutDegree G A (p ⟨0,ht⟩) ≤ cutDegree G A (z ⟨0,ht⟩)) := by
  classical
  obtain ⟨x,hx⟩ := hA
  let D := (Finset.range (Fintype.card V+1)).filter
    (fun t => ∃ z : Fin t → V, PathSequence G z ∧ ∀ i, z i ∈ A)
  have h1 : 1 ∈ D := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,⟨fun _ => x,?_,fun _ => hx⟩⟩
    · have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      exact Finset.mem_range.mpr (by omega)
    · refine ⟨fun i j _ => Subsingleton.elim i j,?_⟩
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      omega
  let hD : D.Nonempty := ⟨1,h1⟩
  let t := D.max' hD
  have ht : 0<t := lt_of_lt_of_le (by decide : 0<1) (Finset.le_max' D 1 h1)
  obtain ⟨_,p,hp,hin⟩ := Finset.mem_filter.mp (Finset.max'_mem D hD)
  have hmax : ¬ ∃ p : Fin (t+1) → V, PathSequence G p ∧ ∀ i, p i ∈ A := by
    rintro ⟨q,hq,hqin⟩
    have hb := Fintype.card_le_of_injective q hq.1
    rw [Fintype.card_fin] at hb
    have hm : t+1 ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),⟨q,hq,hqin⟩⟩
    have h := Finset.le_max' D (t+1) hm
    change t+1 ≤ t at h
    omega
  let E := (Finset.range (A.card+1)).filter
    (fun d => ∃ z : Fin t → V, PathSequence G z ∧ (∀ i, z i ∈ A) ∧
      cutDegree G A (z ⟨0,ht⟩)=d)
  have hE : E.Nonempty := by
    refine ⟨cutDegree G A (p ⟨0,ht⟩),Finset.mem_filter.mpr ⟨?_,⟨p,hp,hin,rfl⟩⟩⟩
    have h := cutDegree_le_card G A (p ⟨0,ht⟩)
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨_,z,hz,hzin,hd⟩ := Finset.mem_filter.mp (Finset.max'_mem E hE)
  refine ⟨t,ht,z,hz,hzin,hmax,?_⟩
  intro q hq hqin
  have hm : cutDegree G A (q ⟨0,ht⟩) ∈ E := by
    refine Finset.mem_filter.mpr ⟨?_,⟨q,hq,hqin,rfl⟩⟩
    have h := cutDegree_le_card G A (q ⟨0,ht⟩)
    exact Finset.mem_range.mpr (by omega)
  rw [hd]
  exact Finset.le_max' E _ hm

/-- Woodall's deletable set. It is nonempty, proper, and costs at most
r times its size in doubled incident-edge count. -/
theorem woodall_deletable_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : Nat) (hfree : CircumferenceLE G r)
    (A : Finset V) (hA : A.Nonempty)
    (hpos : ∀ x ∈ A, 0 < cutDegree G A x) :
    ∃ W : Finset V, W ⊆ A ∧ W.Nonempty ∧ (A \ W).Nonempty ∧
      cutEdges G W A + cutEdges G W (A \ W) ≤ r*W.card := by
  classical
  obtain ⟨t,ht,z,hz,hin,hmax,hbest⟩ := woodall_maximal_path G A hA
  let first : Fin t := ⟨0,ht⟩
  let last : Fin t := ⟨t-1,by omega⟩
  let N := Finset.univ.filter (fun i : Fin t => G.Adj (z first) (z i))
  let W := N.image (z ∘ cyclePred ht)
  let d := cutDegree G A (z first)
  let X := Finset.univ.image (z ∘ Fin.castLE (Nat.min_le_left t r) : Fin (min t r) → V)
  have hXA : X ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hin _
  have hXcard : X.card ≤ r := by
    have hh := Finset.card_image_le (s := (Finset.univ : Finset (Fin (min t r))))
      (f := z ∘ Fin.castLE (Nat.min_le_left t r))
    rw [Finset.card_univ,Fintype.card_fin] at hh
    exact hh.trans (Nat.min_le_right t r)
  have inX (i : Fin t) (hi : i.val<r) : z i ∈ X := by
    let j : Fin (min t r) := ⟨i.val,lt_min i.isLt hi⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hN : N.image z = neighbors G (z first) ∩ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G _ _).mpr
        (Finset.mem_filter.mp hi).2,hin i⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (woodall_endpoint_covered G A ht z hz hin hmax hx)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_neighbors_iff G _ _).mp (Finset.mem_inter.mp hx).1⟩,rfl⟩
  have hd : N.card=d := by
    change N.card=(neighbors G (z first) ∩ A).card
    rw [← hN,Finset.card_image_of_injective _ hz.1]
  have hWcard : W.card=d := by
    change (N.image (z ∘ cyclePred ht)).card=d
    rw [Finset.card_image_of_injective _ (hz.1.comp (cyclePred_injective ht)),hd]
  have hstep (j : Fin t) (hj : j ∈ N) : (cyclePred ht j).val+1=j.val := by
    apply woodall_pred_step ht j
    intro h
    have he : j=first := Fin.ext h
    exact ((Finset.mem_filter.mp hj).2).ne (congrArg z he.symm)
  have hWX : W ⊆ X := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have h := woodall_chord_near G r hfree ht z hz j (Finset.mem_filter.mp hj).2
    exact inX (cyclePred ht j) (by have hh := hstep j hj; omega)
  have hWA : W ⊆ A := hWX.trans hXA
  have hWpos : W.Nonempty := by
    apply Finset.card_pos.mp
    rw [hWcard]
    exact hpos _ (hin first)
  have hlast : z last ∉ W := by
    intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have he' : cyclePred ht j=last := hz.1 he
    have hs := hstep j hj
    rw [he'] at hs
    change t-1+1=j.val at hs
    have hj' := j.isLt
    omega
  have hBpos : (A \ W).Nonempty := ⟨z last,Finset.mem_sdiff.mpr ⟨hin last,hlast⟩⟩
  have hdegree : ∀ x ∈ W, cutDegree G A x ≤ d := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    let i := cyclePred ht j
    let q := z ∘ woodallFlip i
    have hq := woodall_rotate_path G ht z hz i j (hstep j hj) (Finset.mem_filter.mp hj).2
    have hh := hbest q hq (fun a => hin (woodallFlip i a))
    change cutDegree G A (z (woodallFlip i ⟨0,ht⟩)) ≤ d at hh
    rw [woodallFlip_first ht i] at hh
    exact hh
  have hcovered : ∀ x ∈ W, neighbors G x ∩ A ⊆ X := by
    intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    let i := cyclePred ht j
    let q := z ∘ woodallFlip i
    have hq := woodall_rotate_path G ht z hz i j (hstep j hj) (Finset.mem_filter.mp hj).2
    have hy' : y ∈ neighbors G (q ⟨0,ht⟩) ∩ A := by
      change y ∈ neighbors G (z (woodallFlip i ⟨0,ht⟩)) ∩ A
      rw [woodallFlip_first ht i]
      exact hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp
      (woodall_endpoint_covered G A ht q hq (fun a => hin _) hmax hy')
    let v := woodallFlip i a
    have h : v.val<r := woodall_cross_near G r hfree ht z hz i j v
      (hstep j hj) (Finset.mem_filter.mp hj).2
      ((mem_neighbors_iff G _ _).mp (Finset.mem_inter.mp hy).1)
    exact inX v h
  have hcross : ∀ x ∈ W, cutDegree G (A \ W) x ≤ X.card-W.card := by
    intro x hx
    have hsub : neighbors G x ∩ (A \ W) ⊆ X \ W := by
      intro y hy
      obtain ⟨hn,hy'⟩ := Finset.mem_inter.mp hy
      obtain ⟨hya,hyw⟩ := Finset.mem_sdiff.mp hy'
      exact Finset.mem_sdiff.mpr ⟨hcovered x hx (Finset.mem_inter.mpr ⟨hn,hya⟩),hyw⟩
    have hh := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hWX] at hh
    exact hh
  have h1 := cutEdges_degree_upper G A W d hdegree
  have h2 := cutEdges_degree_upper G (A \ W) W (X.card-W.card) hcross
  rw [cutEdges_symm G A W] at h1
  rw [cutEdges_symm G (A \ W) W] at h2
  have hcard := Finset.card_le_card hWX
  have hadd : d+(X.card-W.card)=X.card := by omega
  have hsum : d*W.card+(X.card-W.card)*W.card = X.card*W.card := by
    rw [← Nat.add_mul,hadd]
  have hmul := Nat.mul_le_mul_right W.card hXcard
  exact ⟨W,hWA,hWpos,hBpos,by omega⟩

/-- Erdős–Gallai's circumference bound, proved by Woodall's
longest-path rotation induction, without Dirac or any enumeration. -/
theorem circumference_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : Nat) (hfree : CircumferenceLE G r) :
    ∀ A : Finset V, A.Nonempty → cutEdges G A A ≤ r*(A.card-1) := by
  classical
  have go : ∀ n : Nat, ∀ A : Finset V, A.card=n → A.Nonempty →
      cutEdges G A A ≤ r*(A.card-1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hA
      by_cases hsingle : A.card=1
      · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hsingle
        subst A
        unfold cutEdges cutDegree
        simp [mem_neighbors_iff]
      · have hcard : 1<A.card := by have hp := Finset.card_pos.mpr hA; omega
        obtain ⟨W,hWA,hWp,hBp,hcost⟩ :
            ∃ W : Finset V, W ⊆ A ∧ W.Nonempty ∧ (A \ W).Nonempty ∧
              cutEdges G W A + cutEdges G W (A \ W) ≤ r*W.card := by
          by_cases hp : ∀ x ∈ A, 0 < cutDegree G A x
          · exact woodall_deletable_set G r hfree A hA hp
          · push_neg at hp
            obtain ⟨x,hx,hd⟩ := hp
            let W : Finset V := {x}
            have hw : W ⊆ A := by simpa [W] using hx
            have hB : (A \ W).Nonempty := by
              apply Finset.card_pos.mp
              rw [Finset.card_sdiff_of_subset hw]
              simp [W]
              omega
            have hb := cutDegree_mono_set G x (Finset.sdiff_subset : A \ W ⊆ A)
            refine ⟨W,hw,by simp [W],hB,?_⟩
            unfold cutEdges
            simp only [W,Finset.sum_singleton,Finset.card_singleton,Nat.mul_one]
            change cutDegree G A x + cutDegree G (A \ W) x ≤ r
            omega
        let B := A \ W
        have hBcard : B.card=A.card-W.card := Finset.card_sdiff_of_subset hWA
        have hwp := Finset.card_pos.mpr hWp
        have hbp : 0<B.card := Finset.card_pos.mpr hBp
        have hbl : B.card<n := by omega
        have hb := ih B.card hbl B rfl hBp
        have h1 := cutEdges_split_right G A A W hWA
        have h2 := cutEdges_split_right G B A W hWA
        change cutEdges G A A = cutEdges G A W + cutEdges G A B at h1
        change cutEdges G B A = cutEdges G B W + cutEdges G B B at h2
        rw [cutEdges_symm G A W,cutEdges_symm G A B] at h1
        rw [cutEdges_symm G B W] at h2
        have hcost' : cutEdges G W A + cutEdges G W B ≤ r*W.card := hcost
        have hadd : W.card+(B.card-1)=A.card-1 := by omega
        have he : r*W.card+r*(B.card-1)=r*(A.card-1) := by
          rw [← Nat.mul_add,hadd]
        omega
  intro A hA
  exact go A.card A rfl hA

/-- Unconditional existence of a long cycle above the sharp
Erdős–Gallai threshold. -/
theorem long_cycle_of_dense {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : Nat) (hV : 0 < Fintype.card V)
    (hm : r*(Fintype.card V-1) < 2*edgeCount G) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), r<c ∧ CycleSequence G hc p := by
  classical
  by_contra h
  have hf : CircumferenceLE G r := by
    intro c hc hrc hp
    obtain ⟨p,hp⟩ := hp
    exact h ⟨c,hc,p,hrc,hp⟩
  have hU : (Finset.univ : Finset V).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ]
    exact hV
  have hh := circumference_edge_bound G r hf Finset.univ hU
  have he : cutEdges G Finset.univ Finset.univ = 2*edgeCount G := by
    unfold cutEdges cutDegree
    simp only [Finset.inter_univ,neighbors_eq_neighborFinset,
      SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  rw [he,Finset.card_univ] at hh
  omega

theorem dense13_long_cycle8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 42<edgeCount G) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ CycleSequence G hc p := by
  have hh : 7*(Fintype.card V-1) < 2*edgeCount G := by rw [hn]; omega
  obtain ⟨c,hc,p,hr,hp⟩ := long_cycle_of_dense G 7 (by omega) hh
  exact ⟨c,hc,p,by omega,hp⟩

#print axioms woodall_deletable_set
#print axioms circumference_edge_bound
#print axioms long_cycle_of_dense
#print axioms dense13_long_cycle8
end Erdos580
