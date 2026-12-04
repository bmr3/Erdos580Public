import Erdos580.CircumferenceWoodall
import Erdos580.NearCliqueSeven
import Erdos580.ResidualCoreBridge

namespace Erdos580
open GraphConnection
open scoped BigOperators

theorem woodall_deletable_detail {V : Type*} [Fintype V] [DecidableEq V]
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


def CliqueOnSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y

theorem clique_cut_cap {V : Type*} [Fintype V] [DecidableEq V]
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

theorem clique_cut_total_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) :
    cutEdges G A A ≤ A.card*(A.card-1) := by
  have h := cutEdges_degree_upper G A A (A.card-1) (clique_cut_cap G A)
  rwa [Nat.mul_comm] at h

/-- Equality in a sum of bounded degrees implies pointwise equality. -/
theorem cut_degree_of_saturated_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W A : Finset V) (d : Nat)
    (hcap : ∀ x ∈ W, cutDegree G A x ≤ d)
    (heq : d*W.card ≤ cutEdges G W A) :
    ∀ x ∈ W, cutDegree G A x = d := by
  classical
  intro x hx
  have hh := hcap x hx
  by_contra hn
  have hlt : cutEdges G W A < ∑ _v ∈ W, d := by
    unfold cutEdges
    exact Finset.sum_lt_sum hcap ⟨x,hx,by omega⟩
  have hlt' : cutEdges G W A < d*W.card := by simpa [Nat.mul_comm] using hlt
  omega

theorem clique_of_full_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (hfull : A.card*(A.card-1) ≤ cutEdges G A A) :
    CliqueOnSet G A := by
  classical
  have hdeg := cut_degree_of_saturated_sum G A A (A.card-1)
    (clique_cut_cap G A) (by rwa [Nat.mul_comm])
  intro x hx y hy hne
  have hsub : neighbors G x ∩ A ⊆ A.erase x := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨((mem_neighbors_iff G x v).mp (Finset.mem_inter.mp hv).1).ne.symm,
      (Finset.mem_inter.mp hv).2⟩
  have he : neighbors G x ∩ A = A.erase x := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem hx]
    exact le_of_eq (hdeg x hx).symm
  have hm : y ∈ neighbors G x ∩ A := by
    rw [he]
    exact Finset.mem_erase.mpr ⟨hne.symm,hy⟩
  exact (mem_neighbors_iff G x y).mp (Finset.mem_inter.mp hm).1

/-- The equality step: a saturated Woodall deletion has an exact
seven-vertex support and complete adjacency to its support outside W. -/
theorem woodall_equality_step7 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hfree : CircumferenceLE G 7) (A : Finset V)
    (hA : A.Nonempty) (ha : 1 < A.card)
    (heq : cutEdges G A A = 7*(A.card-1)) :
    ∃ W X : Finset V, W ⊆ X ∧ X ⊆ A ∧ W.Nonempty ∧ (A \ W).Nonempty ∧
      W.card ≤ 6 ∧ X.card=7 ∧
      cutEdges G (A \ W) (A \ W) = 7*((A \ W).card-1) ∧
      (∀ x ∈ W, cutDegree G A x = W.card) ∧
      (∀ x ∈ W, neighbors G x ∩ A ⊆ X) ∧
      (∀ x ∈ W, ∀ y ∈ X \ W, G.Adj x y) := by
  classical
  have hp : ∀ x ∈ A, 0 < cutDegree G A x := by
    intro x hx
    by_contra h
    let B := A.erase x
    have hc : B.card+1=A.card := by rw [Finset.card_erase_of_mem hx]; omega
    have hbp : B.Nonempty := Finset.card_pos.mp (by omega)
    have hb := circumference_edge_bound G 7 hfree B hbp
    have h1 := cutEdges_erase_left G A A x hx
    have h2 := cutEdges_erase_right G B A x hx
    change cutEdges G B A + cutDegree G A x = cutEdges G A A at h1
    change cutEdges G B B + cutDegree G B x = cutEdges G B A at h2
    have hd := cutDegree_mono_set G x (Finset.erase_subset x A)
    change cutDegree G B x ≤ cutDegree G A x at hd
    omega
  obtain ⟨W,X,hWX,hXA,hWp,hBp,hwlt,hXcap,hdegree,hcovered,hcost⟩ :=
    woodall_deletable_detail G 7 hfree A hA hp
  let B := A \ W
  have hWA := hWX.trans hXA
  have hBcard : B.card=A.card-W.card := Finset.card_sdiff_of_subset hWA
  have hwp := Finset.card_pos.mpr hWp
  have hbp : 0 < B.card := Finset.card_pos.mpr hBp
  have hb := circumference_edge_bound G 7 hfree B hBp
  have h1 := cutEdges_split_right G A A W hWA
  have h2 := cutEdges_split_right G B A W hWA
  change cutEdges G A A = cutEdges G A W + cutEdges G A B at h1
  change cutEdges G B A = cutEdges G B W + cutEdges G B B at h2
  rw [cutEdges_symm G A W,cutEdges_symm G A B] at h1
  rw [cutEdges_symm G B W] at h2
  have hcost' : cutEdges G W A + cutEdges G W B ≤ X.card*W.card := hcost
  have hmul := Nat.mul_le_mul_right W.card hXcap
  have hsumcard : W.card+(B.card-1)=A.card-1 := by omega
  have hsumcost : 7*W.card+7*(B.card-1)=7*(A.card-1) := by rw [← Nat.mul_add,hsumcard]
  have hcosteq : cutEdges G W A + cutEdges G W B = 7*W.card := by omega
  have hbeq : cutEdges G B B = 7*(B.card-1) := by omega
  have hX7 : X.card=7 := by
    by_contra hn
    have hm := Nat.mul_le_mul_right W.card (show X.card≤6 by omega)
    omega
  have hcross : ∀ x ∈ W, neighbors G x ∩ B ⊆ X \ W := by
    intro x hx y hy
    obtain ⟨hn,hyB⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyA,hyW⟩ := Finset.mem_sdiff.mp hyB
    exact Finset.mem_sdiff.mpr ⟨hcovered x hx (Finset.mem_inter.mpr ⟨hn,hyA⟩),hyW⟩
  have hYcard : (X \ W).card=7-W.card := by rw [Finset.card_sdiff_of_subset hWX,hX7]
  have hcrosscap : ∀ x ∈ W, cutDegree G B x ≤ 7-W.card := by
    intro x hx
    have h := Finset.card_le_card (hcross x hx)
    rwa [hYcard] at h
  have hU := cutEdges_degree_upper G A W W.card hdegree
  have hR := cutEdges_degree_upper G B W (7-W.card) hcrosscap
  rw [cutEdges_symm G A W] at hU
  rw [cutEdges_symm G B W] at hR
  have hadd : W.card+(7-W.card)=7 := by omega
  have hm : W.card*W.card+(7-W.card)*W.card=7*W.card := by rw [← Nat.add_mul,hadd]
  have hUeq : W.card*W.card ≤ cutEdges G W A := by omega
  have hReq : (7-W.card)*W.card ≤ cutEdges G W B := by omega
  have hdeg := cut_degree_of_saturated_sum G W A W.card hdegree hUeq
  have hdB := cut_degree_of_saturated_sum G W B (7-W.card) hcrosscap hReq
  refine ⟨W,X,hWX,hXA,hWp,hBp,by omega,hX7,hbeq,hdeg,hcovered,?_⟩
  intro x hx y hy
  have h : neighbors G x ∩ B = X \ W := by
    apply Finset.eq_of_subset_of_card_le (hcross x hx)
    rw [hYcard]
    exact le_of_eq (hdB x hx).symm
  have hh : y ∈ neighbors G x ∩ B := by rw [h]; exact hy
  exact (mem_neighbors_iff G x y).mp (Finset.mem_inter.mp hh).1

/-- Exact finite equality structure. A smaller tight graph is either
one vertex or K7. If a new deletion meets K7 at two vertices, an
eight-cycle exists. Consequently the only larger tight graph of
order at most 13 consists of two K7 sharing one vertex. -/
theorem circumference7_equality_through13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hfree : CircumferenceLE G 7) :
    ∀ A : Finset V, A.Nonempty → A.card≤13 →
      cutEdges G A A = 7*(A.card-1) →
      A.card=1 ∨ (A.card=7 ∧ CliqueOnSet G A) ∨
      (A.card=13 ∧ ∃ W B : Finset V, W⊆A ∧ B=A \ W ∧ W.card=6 ∧ B.card=7 ∧
        CliqueOnSet G B ∧ CliqueOnSet G W ∧ ∃ y ∈ B, ∀ x ∈ W, G.Adj x y) := by
  classical
  have go : ∀ n : Nat, ∀ A : Finset V, A.card=n → A.Nonempty → n≤13 →
      cutEdges G A A = 7*(A.card-1) →
      A.card=1 ∨ (A.card=7 ∧ CliqueOnSet G A) ∨
      (A.card=13 ∧ ∃ W B : Finset V, W⊆A ∧ B=A \ W ∧ W.card=6 ∧ B.card=7 ∧
        CliqueOnSet G B ∧ CliqueOnSet G W ∧ ∃ y ∈ B, ∀ x ∈ W, G.Adj x y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hA h13 heq
      have hpos := Finset.card_pos.mpr hA
      by_cases hsmall : n≤7
      · have hcap := clique_cut_total_cap G A
        rw [hn] at hcap heq
        have hnp : 0<n := by omega
        have hh : n=1 ∨ n=7 := by
          interval_cases n <;> norm_num at hcap heq ⊢ <;> omega
        rcases hh with h | h
        · exact Or.inl (hn.trans h)
        · right; left
          have h7 : A.card=7 := hn.trans h
          refine ⟨h7,clique_of_full_cut G A ?_⟩
          have he : cutEdges G A A=42 := by
            have hh : n=7 := h
            rw [hh] at heq
            norm_num at heq
            exact heq
          rw [h7,he]
      · have ha : 1<A.card := by omega
        obtain ⟨W,X,hWX,hXA,hWp,hBp,hw6,hX7,hbeq,hdeg,hcovered,hcross⟩ :=
          woodall_equality_step7 G hfree A hA ha heq
        let B := A \ W
        have hWA := hWX.trans hXA
        have hbc : B.card=A.card-W.card := Finset.card_sdiff_of_subset hWA
        have hwp := Finset.card_pos.mpr hWp
        have hbp := Finset.card_pos.mpr hBp
        have hbl : B.card<n := by omega
        have hB13 : B.card≤13 := by omega
        rcases ih B.card hbl B rfl hBp hB13 hbeq with hb1 | ⟨hb7,hclB⟩ | ⟨hb13,_⟩
        · omega
        · have hY : (X \ W).card=7-W.card := by rw [Finset.card_sdiff_of_subset hWX,hX7]
          have hYB : X \ W ⊆ B := by
            intro y hy
            obtain ⟨hyX,hyW⟩ := Finset.mem_sdiff.mp hy
            exact Finset.mem_sdiff.mpr ⟨hXA hyX,hyW⟩
          have hW6 : W.card=6 := by
            by_contra h
            obtain ⟨x,hx⟩ := hWp
            have hxB : x∉B := fun hxB => (Finset.mem_sdiff.mp hxB).2 hx
            have hsub : X \ W ⊆ neighbors G x ∩ B := by
              intro y hy
              exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G x y).mpr (hcross x hx y hy),hYB hy⟩
            have hh := Finset.card_le_card hsub
            have hxdeg : 2≤cutDegree G B x := by
              change 2≤(neighbors G x ∩ B).card
              omega
            have hBfull : cutEdges G B B=42 := by rw [hbeq,hb7]
            have hBi := internal_degree_sum G B
            change cutEdges G B B=2*edgeCount (G.induce (B : Set V)) at hBi
            have h20 : 20≤edgeCount (G.induce (B : Set V)) := by omega
            exact hfree 8 (by decide) (by decide)
              (cycle8_of_near_clique_and_exterior G B hb7 h20 x hxB hxdeg)
          have hA13 : A.card=13 := by omega
          have hclW : CliqueOnSet G W := by
            intro x hx y hy hne
            have hxX := hWX hx
            have hsub : neighbors G x ∩ A ⊆ X.erase x := by
              intro v hv
              exact Finset.mem_erase.mpr ⟨((mem_neighbors_iff G x v).mp (Finset.mem_inter.mp hv).1).ne.symm,
                hcovered x hx hv⟩
            have he : neighbors G x ∩ A=X.erase x := by
              apply Finset.eq_of_subset_of_card_le hsub
              rw [Finset.card_erase_of_mem hxX,hX7]
              change 7-1 ≤ cutDegree G A x
              rw [hdeg x hx,hW6]
            have hy' : y ∈ neighbors G x ∩ A := by
              rw [he]
              exact Finset.mem_erase.mpr ⟨hne.symm,hWX hy⟩
            exact (mem_neighbors_iff G x y).mp (Finset.mem_inter.mp hy').1
          have hYpos : 0<(X \ W).card := by omega
          obtain ⟨y,hy⟩ := Finset.card_pos.mp hYpos
          exact Or.inr (Or.inr ⟨hA13,W,B,hWA,rfl,hW6,hb7,hclB,hclW,y,hYB hy,
            fun x hx => hcross x hx y hy⟩)
        · omega
  intro A hA h13 heq
  exact go A.card A rfl hA h13 heq

private theorem twoClique7_shape_checked :
    ∀ i j : Fin 13, (pattern 13 twoClique7Edges).Adj i j →
      (i.val < 7 ∧ j.val < 7) ∨ (7 ≤ i.val ∧ 7 ≤ j.val) ∨
      (i=6 ∧ 7 ≤ j.val) ∨ (j=6 ∧ 7 ≤ i.val) := by native_decide

/-- Convert the two complete parts with a shared root into the exact
canonical shape used by the archived core applications. -/
theorem two_clique_shape_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W B : Finset V) (hW : W.card=6) (hB : B.card=7)
    (hd : Disjoint W B) (hclW : CliqueOnSet G W) (hclB : CliqueOnSet G B)
    (y : V) (hy : y ∈ B) (hcross : ∀ x ∈ W, G.Adj x y) :
    Contains G (pattern 13 twoClique7Edges) := by
  classical
  let e : Fin 7 ≃ (B : Set V) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm
  let a := e.symm ⟨y,hy⟩
  let eb : Fin 7 ≃ (B : Set V) := (Equiv.swap 6 a).trans e
  let ew : Fin 6 ≃ (W : Set V) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe W).trans hW)).symm
  have hroot : (eb 6).val=y := by
    change (e (Equiv.swap 6 a 6)).val=y
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  let f : Fin 13 → V := fun i =>
    if h : i.val<7 then (eb ⟨i.val,h⟩).val
    else (ew ⟨i.val-7,by have hi := i.isLt; omega⟩).val
  have hbmem (i : Fin 13) (hi : i.val<7) : f i∈B := by
    simp only [f,dif_pos hi]
    exact (eb ⟨i.val,hi⟩).property
  have hwmem (i : Fin 13) (hi : ¬ i.val<7) : f i∈W := by
    simp only [f,dif_neg hi]
    exact (ew ⟨i.val-7,by have h := i.isLt; omega⟩).property
  have h6 : f 6=y := by
    change f ⟨6,by decide⟩=y
    simpa only [f,dif_pos (by decide : 6<7)] using hroot
  have hinj : Function.Injective f := by
    intro i j he
    by_cases hi : i.val<7 <;> by_cases hj : j.val<7
    · have hh : (eb ⟨i.val,hi⟩).val=(eb ⟨j.val,hj⟩).val := by simpa only [f,dif_pos hi,dif_pos hj] using he
      exact Fin.ext (congrArg (fun x : Fin 7 => x.val) (eb.injective (Subtype.ext hh)))
    · exact False.elim (Finset.disjoint_left.mp hd (hwmem j hj) (he ▸ hbmem i hi))
    · exact False.elim (Finset.disjoint_left.mp hd (hwmem i hi) (he.symm ▸ hbmem j hj))
    · have hh : (ew ⟨i.val-7,by have h := i.isLt; omega⟩).val =
          (ew ⟨j.val-7,by have h := j.isLt; omega⟩).val := by simpa only [f,dif_neg hi,dif_neg hj] using he
      have hv := congrArg (fun x : Fin 6 => x.val) (ew.injective (Subtype.ext hh))
      apply Fin.ext
      change i.val-7=j.val-7 at hv
      omega
  have shape := twoClique7_shape_checked
  refine ⟨f,hinj,?_⟩
  intro i j hadj
  have hn : f i≠f j := fun h => hadj.ne (hinj h)
  rcases shape i j hadj with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨rfl,hj⟩ | ⟨rfl,hi⟩
  · exact hclB _ (hbmem i hi) _ (hbmem j hj) hn
  · exact hclW _ (hwmem i (by omega)) _ (hwmem j (by omega)) hn
  · rw [h6]
    exact G.symm (hcross _ (hwmem j (by omega)))
  · rw [h6]
    exact hcross _ (hwmem i (by omega))

theorem dense13_cycle_or_two_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 42≤edgeCount G) :
    (∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ CycleSequence G hc p) ∨
    Contains G (pattern 13 twoClique7Edges) := by
  classical
  by_cases hfree : CircumferenceLE G 7
  · right
    have hU : (Finset.univ : Finset V).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_univ,hn]
      decide
    have hcard : (Finset.univ : Finset V).card=13 := by simp [hn]
    have hbound := circumference_edge_bound G 7 hfree Finset.univ hU
    have he : cutEdges G Finset.univ Finset.univ=2*edgeCount G := by
      unfold cutEdges cutDegree
      simp only [Finset.inter_univ,neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
      simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
    have hfull : cutEdges G Finset.univ Finset.univ=7*((Finset.univ : Finset V).card-1) := by
      rw [hcard] at hbound
      rw [he] at hbound ⊢
      rw [hcard]
      omega
    rcases circumference7_equality_through13 G hfree Finset.univ hU (by omega) hfull with h | ⟨h,_⟩ | ⟨_,W,B,hWA,hB,hW6,hB7,hclB,hclW,y,hy,hcross⟩
    · omega
    · omega
    · have hd : Disjoint W B := by
        apply Finset.disjoint_left.mpr
        intro x hx hxB
        rw [hB] at hxB
        exact (Finset.mem_sdiff.mp hxB).2 hx
      exact two_clique_shape_of_parts G W B hW6 hB7 hd hclW hclB y hy hcross
  · left
    unfold CircumferenceLE at hfree
    push_neg at hfree
    obtain ⟨c,hc,h7,p,hp⟩ := hfree
    exact ⟨c,hc,p,by omega,hp⟩

#print axioms woodall_equality_step7
#print axioms circumference7_equality_through13
#print axioms dense13_cycle_or_two_cliques
end Erdos580
