import Erdos580.CircumferenceWoodall
import Erdos580.NearCliqueEight

namespace Erdos580
open Screening
open scoped BigOperators

theorem woodall_stability_detail {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : Nat) (hfree : CircumferenceLE G r)
    (A : Finset V) (hA : A.Nonempty)
    (hpos : ∀ x ∈ A, 0 < cutDegree G A x) :
    ∃ W X : Finset V, W ⊆ X ∧ X ⊆ A ∧ W.Nonempty ∧ (A \ W).Nonempty ∧
      W.card < r ∧ X.card ≤ r ∧
      (∀ x ∈ W, cutDegree G A x ≤ W.card) ∧
      (∀ x ∈ W, neighbors G x ∩ A ⊆ X) ∧
      cutEdges G W A + cutEdges G W (A \ W) ≤ X.card*W.card := by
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
  have hfX : z first ∈ X := by
    apply inX first
    have hdpos : 0 < N.card := by rw [hd]; exact hpos _ (hin first)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hdpos
    have hh := woodall_chord_near G r hfree ht z hz j (Finset.mem_filter.mp hj).2
    change 0 < r
    omega
  have hNs : N.image z ⊆ X.erase (z first) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have ha := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨ha.ne.symm,inX j (woodall_chord_near G r hfree ht z hz j ha)⟩
  have hsmall := Finset.card_le_card hNs
  rw [Finset.card_image_of_injective _ hz.1,hd,Finset.card_erase_of_mem hfX] at hsmall
  have hd' : ∀ x ∈ W, cutDegree G A x ≤ W.card := by rw [hWcard]; exact hdegree
  have hwlt : W.card < r := by
    have hp : 0 < X.card := Finset.card_pos.mpr ⟨_,hfX⟩
    omega
  exact ⟨W,X,hWX,hXA,hWpos,hBpos,hwlt,hXcard,hd',hcovered,by omega⟩



theorem stability_cut_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (x : V) (hx : x ∈ A) :
    cutDegree G A x ≤ A.card-1 := by
  classical
  have hsub : neighbors G x ∩ A ⊆ A.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨((mem_neighbors_iff G x y).mp (Finset.mem_inter.mp hy).1).ne.symm,
      (Finset.mem_inter.mp hy).2⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at h
  exact h

theorem stability_cut_total_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) :
    cutEdges G A A ≤ A.card*(A.card-1) := by
  have h := cutEdges_degree_upper G A A (A.card-1) (stability_cut_cap G A)
  rwa [Nat.mul_comm] at h


/-- In the small-deficit regime, no graph of order between r+1
and 2r-2 can attain the Erdős–Gallai bound minus fewer than r-2
doubled edges. This uses saturated longest-path rotations, not
an enumeration of graphs. -/
theorem circumference_small_deficit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r D : Nat) (hr : r=7 ∨ r=8)
    (hD : D<r-2) (hD7 : r=7 → D≤3) (hfree : CircumferenceLE G r) :
    ∀ A : Finset V, A.Nonempty → A.card≤2*r-2 →
      r*(A.card-1) ≤ cutEdges G A A+D →
      A.card=1 ∨ A.card=r := by
  classical
  have go : ∀ n : Nat, ∀ A : Finset V, A.card=n → A.Nonempty → n≤2*r-2 →
      r*(A.card-1) ≤ cutEdges G A A+D → A.card=1 ∨ A.card=r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hA hsize hm
      have hp := Finset.card_pos.mpr hA
      by_cases hsmall : n≤r
      · have hcap := stability_cut_total_cap G A
        rw [hn] at hcap hm ⊢
        have hnpos : 0<n := by omega
        rcases hr with rfl | rfl <;> interval_cases n <;> norm_num at hD hcap hm ⊢ <;> omega
      · have hpos : ∀ x ∈ A, 0<cutDegree G A x := by
          intro x hx
          by_contra hh
          let B := A.erase x
          have hc : B.card+1=A.card := by rw [Finset.card_erase_of_mem hx]; omega
          have hBp : B.Nonempty := Finset.card_pos.mp (by omega)
          have hb := circumference_edge_bound G r hfree B hBp
          have h1 := cutEdges_erase_left G A A x hx
          have h2 := cutEdges_erase_right G B A x hx
          change cutEdges G B A+cutDegree G A x=cutEdges G A A at h1
          change cutEdges G B B+cutDegree G B x=cutEdges G B A at h2
          have hd := cutDegree_mono_set G x (Finset.erase_subset x A)
          change cutDegree G B x≤cutDegree G A x at hd
          have hsum : (B.card-1)+1=A.card-1 := by omega
          have hh' : r*(B.card-1)+r=r*(A.card-1) := by
            calc
              r*(B.card-1)+r = r*((B.card-1)+1) := by simp [Nat.mul_add]
              _ = r*(A.card-1) := by rw [hsum]
          omega
        obtain ⟨W,X,hWX,hXA,hWp,hBp,hwlt,hXcap,hdegree,hcovered,hcost⟩ :=
          woodall_stability_detail G r hfree A hA hpos
        let B := A \ W
        have hWA := hWX.trans hXA
        have hBcard : B.card=A.card-W.card := Finset.card_sdiff_of_subset hWA
        have hwp := Finset.card_pos.mpr hWp
        have hbp := Finset.card_pos.mpr hBp
        have hbl : B.card<n := by omega
        have hBsize : B.card≤2*r-2 := by omega
        have hb := circumference_edge_bound G r hfree B hBp
        have h1 := cutEdges_split_right G A A W hWA
        have h2 := cutEdges_split_right G B A W hWA
        change cutEdges G A A=cutEdges G A W+cutEdges G A B at h1
        change cutEdges G B A=cutEdges G B W+cutEdges G B B at h2
        rw [cutEdges_symm G A W,cutEdges_symm G A B] at h1
        rw [cutEdges_symm G B W] at h2
        have hcost' : cutEdges G W A+cutEdges G W B≤X.card*W.card := hcost
        have hmul := Nat.mul_le_mul_right W.card hXcap
        have hadd : W.card+(B.card-1)=A.card-1 := by omega
        have hsum : r*W.card+r*(B.card-1)=r*(A.card-1) := by rw [← Nat.mul_add,hadd]
        have hBnear : r*(B.card-1)≤cutEdges G B B+D := by omega
        rcases ih B.card hbl B rfl hBp hBsize hBnear with hb1 | hbr
        · omega
        · have hwsmall : W.card≤r-2 := by omega
          have hcross : ∃ x ∈ W, 2≤cutDegree G B x := by
            by_contra hh
            push_neg at hh
            have hC := cutEdges_degree_upper G B W 1 (fun x hx => by have h := hh x hx; omega)
            rw [cutEdges_symm G B W] at hC
            have hU := cutEdges_degree_upper G A W W.card hdegree
            rw [cutEdges_symm G A W] at hU
            have hneed : r*W.card≤W.card*W.card+W.card+D := by omega
            have hWpos : 1≤W.card := by omega
            have hD' : D≤r-3 := by omega
            rcases hr with rfl | rfl
            · have hh' : ∀ w : Nat, 1≤w → w≤5 → ¬ 7*w≤w*w+w+4 := by
                intro w h1 h2
                interval_cases w <;> decide
              exact hh' W.card hWpos hwsmall (by omega)
            · have hh' : ∀ w : Nat, 1≤w → w≤6 → ¬ 8*w≤w*w+w+5 := by
                intro w h1 h2
                interval_cases w <;> decide
              exact hh' W.card hWpos hwsmall (by omega)
          obtain ⟨x,hx,hxd⟩ := hcross
          have hxB : x∉B := fun h => (Finset.mem_sdiff.mp h).2 hx
          have hbi := internal_degree_sum G B
          change cutEdges G B B=2*edgeCount (G.induce (B : Set V)) at hbi
          rcases hr with rfl | rfl
          · have hD3 := hD7 rfl
            rw [hbr] at hBnear
            have hmin : 20≤edgeCount (G.induce (B : Set V)) := by omega
            exact False.elim (hfree 8 (by decide) (by decide)
              (cycle8_of_near_clique_and_exterior G B hbr hmin x hxB hxd))
          · have h26 : 26≤edgeCount (G.induce (B : Set V)) := by rw [hbr] at hBnear; omega
            exact False.elim (hfree 9 (by decide) (by decide)
              (cycle9_of_near_clique_and_exterior G B hbr h26 x hxB hxd))
  intro A hA hsize hm
  exact go A.card A rfl hA hsize hm

theorem cycle8_of_12_edges37 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=12) (hm : 37≤edgeCount G) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ CycleSequence G hc p := by
  classical
  by_contra h
  have hf : CircumferenceLE G 7 := by
    intro c hc hrc hp
    obtain ⟨p,hp⟩ := hp
    exact h ⟨c,hc,p,by omega,hp⟩
  have hU : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ,hn]; decide)
  have he : cutEdges G Finset.univ Finset.univ=2*edgeCount G := by
    unfold cutEdges cutDegree
    simp only [Finset.inter_univ,neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  have hcard : (Finset.univ : Finset V).card=12 := by simp [hn]
  have hh := circumference_small_deficit G 7 3 (Or.inl rfl) (by decide) (by decide) hf Finset.univ hU (by omega) (by rw [he,hcard]; omega)
  omega

theorem cycle9_of_13_edges46 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 46≤edgeCount G) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 9≤c ∧ CycleSequence G hc p := by
  classical
  by_contra h
  have hf : CircumferenceLE G 8 := by
    intro c hc hrc hp
    obtain ⟨p,hp⟩ := hp
    exact h ⟨c,hc,p,by omega,hp⟩
  have hU : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ,hn]; decide)
  have he : cutEdges G Finset.univ Finset.univ=2*edgeCount G := by
    unfold cutEdges cutDegree
    simp only [Finset.inter_univ,neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  have hcard : (Finset.univ : Finset V).card=13 := by simp [hn]
  have hh := circumference_small_deficit G 8 4 (Or.inr rfl) (by decide) (by decide) hf Finset.univ hU (by omega) (by rw [he,hcard]; omega)
  omega

#print axioms circumference_small_deficit
#print axioms cycle8_of_12_edges37
#print axioms cycle9_of_13_edges46
end Erdos580
