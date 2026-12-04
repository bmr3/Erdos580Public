import Erdos580.PathExtremalCycle
import Erdos580.RefinedPeeling

namespace Erdos580
open scoped BigOperators

theorem isolated_part_five_or_six {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hdeg : ∀ v, 4 ≤ (neighbors G v).card)
    (hP : ¬ ∃ p : Fin 9 → V, PathSequence G p)
    (hC7 : ¬ ∃ p : Fin 7 → V, CycleSequence G (by decide) p)
    (hC8 : ¬ ∃ p : Fin 8 → V, CycleSequence G (by decide) p) :
    ∃ C : Finset V, 5 ≤ C.card ∧ C.card ≤ 6 ∧
      ∀ x ∈ C, ∀ y ∉ C, ¬ G.Adj x y := by
  classical
  let A := (Finset.range 9).filter
    (fun t => ∃ z : Fin t → V, PathSequence G z)
  let v : V := Classical.choice (inferInstance : Nonempty V)
  have h1A : 1 ∈ A := by
    refine Finset.mem_filter.mpr ⟨by decide,⟨fun _ => v,?_⟩⟩
    refine ⟨fun i j _ => Subsingleton.elim i j,?_⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hA : A.Nonempty := ⟨1,h1A⟩
  let t := A.max' hA
  have ht : 0 < t := lt_of_lt_of_le (by decide : 0 < 1) (Finset.le_max' A 1 h1A)
  obtain ⟨ht9,⟨z,hz⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem A hA)
  have ht8 : t ≤ 8 := by have h := Finset.mem_range.mp ht9; omega
  have hmax : ¬ ∃ p : Fin (t+1) → V, PathSequence G p := by
    intro h
    by_cases hsmall : t+1 < 9
    · have hm : t+1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsmall,h⟩
      have he := Finset.le_max' A (t+1) hm
      omega
    · have he : t+1=9 := by omega
      rw [he] at h
      exact hP h
  have hlo := maximal_path_low_ends G ht hmax z hz
  have hleft := hdeg (z ⟨0,ht⟩)
  have hright := hdeg (z ⟨t-1,by omega⟩)
  have ht5 : 5 ≤ t := by omega
  obtain ⟨p,hp⟩ := longest_path_closes_of_degree_sum G ht z hz hmax (by omega)
  have ht6 : t ≤ 6 := by
    by_contra h
    have hex : ∃ (hpos : 0 < t) (q : Fin t → V), CycleSequence G hpos q := ⟨ht,p,hp⟩
    have hh : t = 7 ∨ t = 8 := by omega
    rcases hh with he | he
    · rw [he] at hex
      obtain ⟨_,q,hq⟩ := hex
      exact hC7 ⟨q,hq⟩
    · rw [he] at hex
      obtain ⟨_,q,hq⟩ := hex
      exact hC8 ⟨q,hq⟩
  let C := Finset.univ.image p
  have hc : C.card = t := by simp [C,Finset.card_image_of_injective _ hp.1.1]
  refine ⟨C,by omega,by omega,?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact cycle_isolated_of_no_longer_path G ht p hp hmax i y
    (fun j he => hy (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩))


theorem peeling_internal_capacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) :
    cutEdges G A A ≤ A.card * (A.card-1) := by
  classical
  unfold cutEdges
  calc
    _ ≤ ∑ _x ∈ A, (A.card-1) := by
      apply Finset.sum_le_sum
      intro x hx
      have hsub : neighbors G x ∩ A ⊆ A.erase x := by
        intro y hy
        obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨((mem_neighbors_iff G x y).mp hn).ne.symm,ha⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx] at h
      exact h
    _ = _ := by simp [Nat.mul_comm]


/-- Induction on induced vertex sets, not on the space of graphs.
In the absence of P9, C7 and C8 a nonempty set has at most
3 times its order minus 3 internal edges. -/
theorem p9_c7_c8_free_peeling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hP : ¬ ∃ p : Fin 9 → V, PathSequence G p)
    (h7 : ¬ ∃ p : Fin 7 → V, CycleSequence G (by decide) p)
    (h8 : ¬ ∃ p : Fin 8 → V, CycleSequence G (by decide) p) :
    ∀ A : Finset V, A.Nonempty → cutEdges G A A + 6 ≤ 6*A.card := by
  classical
  have go : ∀ n : Nat, ∀ A : Finset V, A.card = n → A.Nonempty →
      cutEdges G A A + 6 ≤ 6*A.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hA
      have hpos : 0 < A.card := Finset.card_pos.mpr hA
      by_cases hsmall : n ≤ 6
      · have hcap := peeling_internal_capacity G A
        rw [hn] at hcap ⊢
        have hnpos : 0 < n := by omega
        interval_cases n <;> norm_num at hcap ⊢ <;> omega
      · by_cases hlow : ∃ x ∈ A, cutDegree G A x ≤ 3
        · obtain ⟨x,hx,hd⟩ := hlow
          let B := A.erase x
          have hB : B.card = n-1 := by
            rw [Finset.card_erase_of_mem hx,hn]
          have hBpos : 0 < B.card := by omega
          have hBlt : B.card < n := by omega
          have hb := ih B.card hBlt B rfl (Finset.card_pos.mp hBpos)
          have h1 := cutEdges_erase_left G A A x hx
          have h2 := cutEdges_erase_right G B A x hx
          change cutEdges G B A + cutDegree G A x = cutEdges G A A at h1
          change cutEdges G B B + cutDegree G B x = cutEdges G B A at h2
          have hd' : cutDegree G B x ≤ cutDegree G A x :=
            cutDegree_mono_set G x (Finset.erase_subset x A)
          rw [hn]
          omega
        · let K := G.induce (A : Set V)
          obtain ⟨x,hx⟩ := hA
          letI : Nonempty (A : Set V) := ⟨⟨x,hx⟩⟩
          have hkdeg : ∀ v : (A : Set V), 4 ≤ (neighbors K v).card := by
            intro v
            have h : 4 ≤ cutDegree G A v.val := by
              by_contra hh
              exact hlow ⟨v.val,v.property,by omega⟩
            rw [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
            exact (induced_degree_eq_cut G A v).symm ▸ h
          have liftPath {t : Nat} (p : Fin t → (A : Set V))
              (hp : PathSequence K p) : PathSequence G (Subtype.val ∘ p) := by
            refine ⟨Subtype.val_injective.comp hp.1,?_⟩
            intro i j hij
            exact hp.2 i j hij
          have liftCycle {t : Nat} (ht : 0 < t) (p : Fin t → (A : Set V))
              (hp : CycleSequence K ht p) : CycleSequence G ht (Subtype.val ∘ p) :=
            ⟨liftPath p hp.1,hp.2⟩
          have hkP : ¬ ∃ p : Fin 9 → (A : Set V), PathSequence K p := by
            rintro ⟨p,hp⟩
            exact hP ⟨_,liftPath p hp⟩
          have hk7 : ¬ ∃ p : Fin 7 → (A : Set V), CycleSequence K (by decide) p := by
            rintro ⟨p,hp⟩
            exact h7 ⟨_,liftCycle (by decide) p hp⟩
          have hk8 : ¬ ∃ p : Fin 8 → (A : Set V), CycleSequence K (by decide) p := by
            rintro ⟨p,hp⟩
            exact h8 ⟨_,liftCycle (by decide) p hp⟩
          obtain ⟨D,hD5,hD6,hcut⟩ :=
            isolated_part_five_or_six K hkdeg hkP hk7 hk8
          let C := D.image (fun v : (A : Set V) => v.val)
          let B := A \ C
          have hCA : C ⊆ A := by
            intro v hv
            obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
            exact u.property
          have hcard : C.card = D.card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          have hB : B.card = n-C.card := by
            dsimp [B]
            rw [Finset.card_sdiff_of_subset hCA,hn]
          have hBpos : 0 < B.card := by omega
          have hBlt : B.card < n := by omega
          have hb := ih B.card hBlt B rfl (Finset.card_pos.mp hBpos)
          have hzero : cutEdges G C B = 0 := by
            unfold cutEdges
            apply Finset.sum_eq_zero
            intro v hv
            obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
            unfold cutDegree
            have hz : neighbors G u.val ∩ B = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro w hw
              obtain ⟨hnw,hwB⟩ := Finset.mem_inter.mp hw
              obtain ⟨hwA,hwC⟩ := Finset.mem_sdiff.mp hwB
              let z : (A : Set V) := ⟨w,hwA⟩
              have hzD : z ∉ D := fun h =>
                hwC (Finset.mem_image.mpr ⟨z,h,rfl⟩)
              exact hcut u hu z hzD ((mem_neighbors_iff G _ _).mp hnw)
            rw [hz,Finset.card_empty]
          have hz' : cutEdges G B C = 0 := by rwa [cutEdges_symm G B C]
          have h1 := cutEdges_split_right G A A C hCA
          have h2 := cutEdges_split_right G C A C hCA
          have h3 := cutEdges_split_right G B A C hCA
          change cutEdges G A A = cutEdges G A C + cutEdges G A B at h1
          change cutEdges G C A = cutEdges G C C + cutEdges G C B at h2
          change cutEdges G B A = cutEdges G B C + cutEdges G B B at h3
          rw [cutEdges_symm G A C,cutEdges_symm G A B] at h1
          have hcap := peeling_internal_capacity G C
          have hCcap : cutEdges G C C ≤ 6*C.card := by
            have h5 : 5 ≤ C.card := by omega
            have h6 : C.card ≤ 6 := by omega
            nlinarith [Nat.mul_le_mul_left C.card (show C.card-1 ≤ 6 by omega)]
          omega
  intro A hA
  exact go A.card A rfl hA

theorem p9_c7_c8_free_edges_le36 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V = 13)
    (hP : ¬ ∃ p : Fin 9 → V, PathSequence G p)
    (h7 : ¬ ∃ p : Fin 7 → V, CycleSequence G (by decide) p)
    (h8 : ¬ ∃ p : Fin 8 → V, CycleSequence G (by decide) p) :
    edgeCount G ≤ 36 := by
  classical
  have hU : (Finset.univ : Finset V).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ,hn]
    decide
  have h := p9_c7_c8_free_peeling G hP h7 h8 Finset.univ hU
  have he : cutEdges G Finset.univ Finset.univ = 2*edgeCount G := by
    unfold cutEdges cutDegree
    simp only [Finset.inter_univ,neighbors_eq_neighborFinset,
      SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  rw [he,Finset.card_univ,hn] at h
  omega

#print axioms isolated_part_five_or_six
#print axioms p9_c7_c8_free_peeling
#print axioms p9_c7_c8_free_edges_le36
end Erdos580
