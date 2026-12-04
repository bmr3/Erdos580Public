import Erdos580.CircumferenceStability
import Erdos580.DenseCycleShortening
import Erdos580.ShortArmCycles

namespace Erdos580
open GraphConnection
open scoped BigOperators

private theorem cycle_edge_step {c : Nat} (u v : Fin c)
    (h : (u.val,v.val) ∈ cycleEdges c) :
    u.val+1=v.val ∨ (u.val+1=c ∧ v.val=0) := by
  unfold cycleEdges at h
  obtain ⟨j,_,he⟩ := List.mem_map.mp h
  have h1 : j=u.val := congrArg Prod.fst he
  have h2 : (j+1)%c=v.val := congrArg Prod.snd he
  rw [h1] at h2
  by_cases hlt : u.val+1<c
  · exact Or.inl (by rwa [Nat.mod_eq_of_lt hlt] at h2)
  · have hu := u.isLt
    have hEq : u.val+1=c := by omega
    rw [hEq,Nat.mod_self] at h2
    exact Or.inr ⟨hEq,h2.symm⟩


theorem sequence_pattern_adj {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (u v : Fin c) (h : (pattern c (cycleEdges c)).Adj u v) :
    G.Adj (z u) (z v) := by
  rcases h.2 with h | h
  · exact cycle_adjacency G hc z hz u v (cycle_edge_step u v h)
  · exact G.symm (cycle_adjacency G hc z hz v u (cycle_edge_step v u h))

/-- Degree counting for a partition, with all intermediate terms
typed before arithmetic normalization. -/
private theorem partition_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) :
    2*edgeCount G = cutEdges G C C + 2*cutEdges G C ((Finset.univ : Finset V) \ C)
      + cutEdges G ((Finset.univ : Finset V) \ C) ((Finset.univ : Finset V) \ C) := by
  classical
  let R : Finset V := Finset.univ \ C
  have hCU : C ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  have h1 := cutEdges_split_right G Finset.univ Finset.univ C hCU
  have h2 := cutEdges_split_right G C Finset.univ C hCU
  have h3 := cutEdges_split_right G R Finset.univ C hCU
  change cutEdges G Finset.univ Finset.univ = cutEdges G Finset.univ C + cutEdges G Finset.univ R at h1
  change cutEdges G C Finset.univ = cutEdges G C C + cutEdges G C R at h2
  change cutEdges G R Finset.univ = cutEdges G R C + cutEdges G R R at h3
  rw [cutEdges_symm G Finset.univ C,cutEdges_symm G Finset.univ R] at h1
  rw [cutEdges_symm G R C] at h3
  have he : cutEdges G Finset.univ Finset.univ=2*edgeCount G := by
    unfold cutEdges cutDegree
    simp only [Finset.inter_univ,neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  change 2*edgeCount G = cutEdges G C C + 2*cutEdges G C R + cutEdges G R R
  omega

private theorem singleton_internal_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : R.card=1) :
    cutEdges G R R=0 := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hR
  rw [hx]
  unfold cutEdges
  rw [Finset.sum_singleton]
  apply cutDegree_zero_of_independent
  · intro u hu v hv
    rw [Finset.mem_singleton] at hu hv
    subst u
    subst v
    exact G.loopless.irrefl x
  · exact Finset.mem_singleton.mpr rfl

private theorem induced_cycle_density12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 46≤edgeCount G)
    (hno : ¬ ∃ p : Fin 13 → V, CycleSequence G (by decide) p)
    (p : Fin 12 → V) (hp : CycleSequence G (by decide) p) :
    144 < 4*edgeCount (G.induce ((Finset.univ.image p : Finset V) : Set V)) := by
  classical
  let C : Finset V := Finset.univ.image p
  let R : Finset V := Finset.univ \ C
  have hC : C.card=12 := by
    change (Finset.univ.image p).card=12
    rw [Finset.card_image_of_injective _ hp.1.1,Finset.card_univ,Fintype.card_fin]
  have hCU : C ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  have hR : R.card=1 := by
    change ((Finset.univ : Finset V) \ C).card=1
    rw [Finset.card_sdiff_of_subset hCU,Finset.card_univ,hn,hC]
  have hzero := singleton_internal_zero G R hR
  have hcap : ∀ x ∈ R, cutDegree G C x ≤ 6 := by
    intro x hx
    have hxC : x∉C := (Finset.mem_sdiff.mp hx).2
    have hout : ∀ i, p i≠x := fun i he =>
      hxC (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
    have hhalf := cycle_neighbor_half G (by decide : 0<12) p hp x hout hno
    change 2*cutDegree G C x≤12 at hhalf
    omega
  have hcross := cutEdges_degree_upper G C R 6 hcap
  rw [hR] at hcross
  have hsum := partition_degree_sum G C
  change 2*edgeCount G = cutEdges G C C + 2*cutEdges G C R + cutEdges G R R at hsum
  have hinside := internal_degree_sum G C
  change cutEdges G C C=2*edgeCount (G.induce (C : Set V)) at hinside
  change 144<4*edgeCount (G.induce (C : Set V))
  omega

/-- Lift a twelve-cycle into its induced graph and shorten it there. -/
private theorem shorten_induced_cycle12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : Fin 12 → V) (hp : CycleSequence G (by decide) p)
    (hd : 144<4*edgeCount (G.induce ((Finset.univ.image p : Finset V) : Set V))) :
    ∃ z : Fin 9 → V, CycleSequence G (by decide) z := by
  classical
  let C : Finset V := Finset.univ.image p
  let K : SimpleGraph (C : Set V) := G.induce (C : Set V)
  have hC : C.card=12 := by
    change (Finset.univ.image p).card=12
    rw [Finset.card_image_of_injective _ hp.1.1,Finset.card_univ,Fintype.card_fin]
  have hK : Fintype.card (C : Set V)=12 := (Fintype.card_coe C).trans hC
  have hpi (i : Fin 12) : p i ∈ C := by
    change p i ∈ Finset.univ.image p
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let q : Fin 12 → (C : Set V) := fun i => ⟨p i,hpi i⟩
  have hq : CycleSequence K (by decide) q := by
    constructor
    · constructor
      · intro i j h
        exact hp.1.1 (congrArg Subtype.val h)
      · intro i j hij
        exact hp.1.2 i j hij
    · exact hp.2
  have hd' : 144<4*edgeCount K := hd
  obtain ⟨z,hz⟩ := dense_hamiltonian12_9 K hK q hq hd'
  let w : Fin 9 → V := fun i => (z i).val
  refine ⟨w,⟨⟨?_,?_⟩,?_⟩⟩
  · intro i j h
    exact hz.1.1 (Subtype.ext h)
  · intro i j hij
    exact hz.1.2 i j hij
  · exact hz.2

theorem dense13_cycle12_to9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 46≤edgeCount G)
    (hno : ¬ ∃ p : Fin 13 → V, CycleSequence G (by decide) p)
    (p : Fin 12 → V) (hp : CycleSequence G (by decide) p) :
    ∃ z : Fin 9 → V, CycleSequence G (by decide) z :=
  shorten_induced_cycle12 G p hp (induced_cycle_density12 G hn hm hno p hp)

theorem selected_spider_cycle11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=11) (hm : 32≤edgeCount G) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 7≤c ∧ c≤11 ∧ CycleSequence G hc p := by
  obtain ⟨c,hc,p,hc7,hp⟩ := long_cycle_of_dense G 6 (by omega) (by rw [hn]; omega)
  have hcard := Fintype.card_le_of_injective p hp.1.1
  rw [Fintype.card_fin,hn] at hcard
  exact ⟨c,hc,p,by omega,hcard,hp⟩

theorem selected_spider_cycle12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=12) (hm : 37≤edgeCount G) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ c≤11 ∧ CycleSequence G hc p := by
  obtain ⟨c,hc,p,hc8,hp⟩ := cycle8_of_12_edges37 G hn hm
  have hcard := Fintype.card_le_of_injective p hp.1.1
  rw [Fintype.card_fin,hn] at hcard
  by_cases h : c≤11
  · exact ⟨c,hc,p,by omega,h,hp⟩
  · have he : c=12 := by omega
    subst c
    obtain ⟨z,hz⟩ := dense_hamiltonian12_8 G hn p hp (by omega)
    exact ⟨8,by decide,z,by decide,by decide,hz⟩

theorem selected_spider_cycle13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 46≤edgeCount G) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 9≤c ∧ c≤11 ∧ CycleSequence G hc p := by
  classical
  by_cases h13 : ∃ p : Fin 13 → V, CycleSequence G (by decide) p
  · obtain ⟨p,hp⟩ := h13
    obtain ⟨z,hz⟩ := dense_hamiltonian13_9 G hn p hp (by omega)
    exact ⟨9,by decide,z,by decide,by decide,hz⟩
  · obtain ⟨c,hc,p,hc9,hp⟩ := cycle9_of_13_edges46 G hn hm
    have hcard := Fintype.card_le_of_injective p hp.1.1
    rw [Fintype.card_fin,hn] at hcard
    by_cases h : c≤11
    · exact ⟨c,hc,p,hc9,h,hp⟩
    · by_cases h12 : c=12
      · subst c
        obtain ⟨z,hz⟩ := dense13_cycle12_to9 G hn hm h13 p hp
        exact ⟨9,by decide,z,by decide,by decide,hz⟩
      · have he : c=13 := by omega
        subst c
        exact False.elim (h13 ⟨p,hp⟩)

#print axioms selected_spider_cycle11
#print axioms selected_spider_cycle12
#print axioms selected_spider_cycle13
end Erdos580
