import Erdos580.LongPathFinish
import Erdos580.EdgeCounts

namespace Erdos580
open scoped BigOperators

/-- Any cycle in a graph without a one-vertex-longer path is isolated
from its complement. This needs neither connectivity nor extremal theory. -/
theorem cycle_isolated_of_no_longer_path {V : Type*} [DecidableEq V]
    {c : Nat} (G : SimpleGraph V) (hc : 0 < c)
    (z : Fin c → V) (hz : CycleSequence G hc z)
    (hfree : ¬ ∃ p : Fin (c+1) → V, PathSequence G p) :
    ∀ i : Fin c, ∀ w : V, (∀ j, z j ≠ w) → ¬ G.Adj (z i) w := by
  intro i w hf ha
  obtain ⟨p,hp,_,_⟩ := cycle_append_outside G hc z hz i w hf ha
  exact hfree ⟨p,hp⟩

/-- In an isolated finite part, each degree is bounded by the part size
minus one, and saturation gives all edges of the clique. -/
theorem isolated_part_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V)
    (hcut : ∀ x ∈ C, ∀ y ∉ C, ¬ G.Adj x y)
    (x : V) (hx : x ∈ C) :
    (neighbors G x).card ≤ C.card-1 ∧
    (C.card-1 ≤ (neighbors G x).card →
      ∀ y ∈ C, x ≠ y → G.Adj x y) := by
  classical
  have hsub : neighbors G x ⊆ C.erase x := by
    intro y hy
    have ha := (mem_neighbors_iff G x y).mp hy
    exact Finset.mem_erase.mpr ⟨ha.ne.symm,by
      by_contra hn
      exact hcut x hx y hn ha⟩
  have hcard : (C.erase x).card = C.card-1 := Finset.card_erase_of_mem hx
  refine ⟨by simpa only [hcard] using Finset.card_le_card hsub,?_⟩
  intro h y hy hne
  have he : neighbors G x = C.erase x :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact h)
  apply (mem_neighbors_iff G x y).mp
  rw [he]
  exact Finset.mem_erase.mpr ⟨hne.symm,hy⟩

/-- An isolated part with maximal total degree is a clique. -/
theorem isolated_part_clique_of_saturation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V)
    (hcut : ∀ x ∈ C, ∀ y ∉ C, ¬ G.Adj x y)
    (hfull : C.card * (C.card-1) ≤ ∑ x ∈ C, (neighbors G x).card) :
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y := by
  classical
  intro x hx y hy hne
  have hdeg : C.card-1 ≤ (neighbors G x).card := by
    by_contra h
    have hs : (∑ v ∈ C, (neighbors G v).card) <
        ∑ _v ∈ C, (C.card-1) := by
      apply Finset.sum_lt_sum
      · intro v hv
        exact (isolated_part_degree G C hcut v hv).1
      · exact ⟨x,hx,by omega⟩
    have hs' : (∑ v ∈ C, (neighbors G v).card) < C.card * (C.card-1) := by
      simpa [Nat.mul_comm] using hs
    exact (not_lt_of_ge hfull) hs'
  exact (isolated_part_degree G C hcut x hx).2 hdeg y hy hne

/-- The C8 branch of the exact P9 extremal problem is elementary:
an isolated eight-cycle splits the 13 vertices into parts 8 and 5,
whose combined capacity is exactly 38 edges. Equality forces cliques.
No enumeration of host graphs and no Faudree–Schelp premise is used. -/
theorem p9_free_cycle8_clique_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V = 13)
    (hm : 38 ≤ edgeCount G)
    (hfree : ¬ ∃ p : Fin 9 → V, PathSequence G p)
    (z : Fin 8 → V) (hz : CycleSequence G (by decide) z) :
    ∃ C : Finset V, C.card = 8 ∧ Cᶜ.card = 5 ∧
      (∀ x ∈ C, ∀ y ∉ C, ¬ G.Adj x y) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, x ≠ y → G.Adj x y) ∧
      edgeCount G = 38 := by
  classical
  let C := Finset.univ.image z
  have hc : C.card = 8 := by
    simp [C,Finset.card_image_of_injective _ hz.1.1]
  have hd : Cᶜ.card = 5 := by
    rw [Finset.card_compl,hn,hc]
  have hcut : ∀ x ∈ C, ∀ y ∉ C, ¬ G.Adj x y := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact cycle_isolated_of_no_longer_path G (by decide : 0 < 8) z hz hfree i y
      (fun j he => hy (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩))
  have hcut' : ∀ x ∈ Cᶜ, ∀ y ∉ Cᶜ, ¬ G.Adj x y := by
    intro x hx y hy ha
    have hy' : y ∈ C := by simpa using hy
    exact hcut y hy' x (Finset.mem_compl.mp hx) (G.symm ha)
  have h1 : (∑ x ∈ C, (neighbors G x).card) ≤ 56 := by
    calc
      _ ≤ ∑ _x ∈ C, (C.card-1) :=
        Finset.sum_le_sum (fun x hx => (isolated_part_degree G C hcut x hx).1)
      _ = 56 := by simp [hc]
  have h2 : (∑ x ∈ Cᶜ, (neighbors G x).card) ≤ 20 := by
    calc
      _ ≤ ∑ _x ∈ Cᶜ, (Cᶜ.card-1) :=
        Finset.sum_le_sum (fun x hx => (isolated_part_degree G Cᶜ hcut' x hx).1)
      _ = 20 := by simp [hd]
  have hsum : (∑ x ∈ C, (neighbors G x).card) +
      (∑ x ∈ Cᶜ, (neighbors G x).card) = 2 * edgeCount G := by
    rw [Finset.sum_add_sum_compl]
    simp only [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  refine ⟨C,hc,hd,hcut,?_,?_,by omega⟩
  · apply isolated_part_clique_of_saturation G C hcut
    rw [hc]
    omega
  · apply isolated_part_clique_of_saturation G Cᶜ hcut'
    rw [hd]
    omega

#print axioms cycle_isolated_of_no_longer_path
#print axioms isolated_part_clique_of_saturation
#print axioms p9_free_cycle8_clique_partition
/-- The endpoints of a longest path have no neighbors outside it.
Together with the already certified endpoint switching argument, this
forces a cycle of the same order if the two degrees sum to that order. -/
theorem longest_path_closes_of_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c : Nat} (hc : 0 < c)
    (z : Fin c → V) (hz : PathSequence G z)
    (hmax : ¬ ∃ p : Fin (c+1) → V, PathSequence G p)
    (hdeg : c ≤ (neighbors G (z ⟨0,hc⟩)).card +
      (neighbors G (z ⟨c-1,by omega⟩)).card) :
    ∃ p : Fin c → V, CycleSequence G hc p := by
  classical
  let C := Finset.univ.image z
  have hr : neighbors G (z ⟨c-1,by omega⟩) ⊆ C := by
    intro w hw
    by_contra h
    have hf : ∀ i, z i ≠ w := fun i he =>
      h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
    obtain ⟨p,hp,_,_⟩ := pathSequence_append_keep G hc z hz w hf
      ((mem_neighbors_iff G _ _).mp hw)
    exact hmax ⟨p,hp⟩
  have hl : neighbors G (z ⟨0,hc⟩) ⊆ C := by
    intro w hw
    by_contra h
    let q := z ∘ reverseIndex
    have hf : ∀ i, q i ≠ w := fun i he =>
      h (Finset.mem_image.mpr ⟨reverseIndex i,Finset.mem_univ _,he⟩)
    have he : reverseIndex (⟨c-1,by omega⟩ : Fin c) = ⟨0,hc⟩ := by
      apply Fin.ext
      change c-1-(c-1)=0
      omega
    have ha : G.Adj (q ⟨c-1,by omega⟩) w := by
      change G.Adj (z (reverseIndex ⟨c-1,by omega⟩)) w
      rw [he]
      exact (mem_neighbors_iff G _ _).mp hw
    obtain ⟨p,hp,_,_⟩ := pathSequence_append_keep G hc q
      (pathSequence_reverse G z hz) w hf ha
    exact hmax ⟨p,hp⟩
  by_contra hno
  have hh := path_internal_endpoint_sum G hc z hz hno
  change (neighbors G (z ⟨0,hc⟩) ∩ C).card +
      (neighbors G (z ⟨c-1,by omega⟩) ∩ C).card ≤ c-1 at hh
  rw [Finset.inter_eq_left.mpr hl,Finset.inter_eq_left.mpr hr] at hh
  omega

/-- Structural peeling step for the C8-free, P9-free branch. If there
is no vertex of degree at most three, a longest path closes and yields
an isolated part with five to seven vertices. This is a graph-theoretic
alternative to enumerating dense 13-vertex hosts. -/
theorem short_isolated_cycle_of_min_degree_four {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hdeg : ∀ v, 4 ≤ (neighbors G v).card)
    (hP : ¬ ∃ p : Fin 9 → V, PathSequence G p)
    (hC : ¬ ∃ p : Fin 8 → V, CycleSequence G (by decide) p) :
    ∃ C : Finset V, 5 ≤ C.card ∧ C.card ≤ 7 ∧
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
  have ht7 : t ≤ 7 := by
    by_contra h
    have he : t=8 := by omega
    have hex : ∃ (hpos : 0 < t) (q : Fin t → V), CycleSequence G hpos q := ⟨ht,p,hp⟩
    rw [he] at hex
    obtain ⟨_,q,hq⟩ := hex
    exact hC ⟨q,hq⟩
  let C := Finset.univ.image p
  have hc : C.card = t := by simp [C,Finset.card_image_of_injective _ hp.1.1]
  refine ⟨C,by omega,by omega,?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact cycle_isolated_of_no_longer_path G ht p hp hmax i y
    (fun j he => hy (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩))

#print axioms longest_path_closes_of_degree_sum
#print axioms short_isolated_cycle_of_min_degree_four

end Erdos580
