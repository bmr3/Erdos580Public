import Target35Kernel.KopylovCrossPath

namespace Erdos580.Target35Kernel
open Erdos580

section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem clique_cutDegree (G : SimpleGraph V) (C : Finset V)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (x : V) (hx : x ∈ C) :
    cutDegree G C x = C.card-1 := by
  classical
  unfold cutDegree
  have he : neighbors G x ∩ C = C.erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨hn,hm⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_erase.mpr ⟨?_,hm⟩
      intro h
      subst y
      exact G.irrefl ((mem_neighbors_iff G x x).mp hn)
    · intro hy
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G x y).mpr
        (hc x hx y hm (Ne.symm hne)),hm⟩
  rw [he,Finset.card_erase_of_mem hx]

/-- Outside a maximal stable core, no vertex can be adjacent to the whole
core when its size exceeds the deletion threshold. -/
theorem outside_core_nonedge (G : SimpleGraph V) (d : Nat)
    {A C : Finset V} (hp : Peels G d A C) (hc : StableCore G d C)
    (hcard : d < C.card) (v : V) (hv : v ∈ A) (hnot : v ∉ C) :
    ∃ u ∈ C, ¬ G.Adj u v := by
  classical
  by_contra h
  push_neg at h
  have hsub : C ⊆ neighbors G v ∩ C := by
    intro u hu
    exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G v u).mpr (G.symm (h u hu)),hu⟩
  have hvdeg : C.card ≤ cutDegree G C v := Finset.card_le_card hsub
  have hins : C ⊆ insert v C := fun u hu => Finset.mem_insert_of_mem hu
  have hstable : StableCore G d (insert v C) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      exact lt_of_lt_of_le (lt_of_lt_of_le hcard hvdeg) (cutDegree_mono_set G hins v)
    · exact lt_of_lt_of_le (hc u hu) (cutDegree_mono_set G hins u)
  have hA : insert v C ⊆ A := by
    intro u hu
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      exact hv
    · exact peels_subset G d hp hu
  exact hnot (stableCore_survives G d hp (insert v C) hstable hA (Finset.mem_insert_self v C))

/-- The second disintegration threshold yields the same core, conditional
on the long-nonedge and endpoint-cycle premises. -/
theorem core_second_peeling (G : SimpleGraph V) (h : Nat)
    (hfree : CircumferenceLE G (h-1)) (hsat : LongNonedges G h)
    (hend : EndpointDegreeBound G h) (A C : Finset V)
    (hp : Peels G ((h-1)/2) A C) (hc : StableCore G ((h-1)/2) C)
    (hn : C.Nonempty) :
    Peels G (h-C.card) A C := by
  classical
  have hr := stableCore_card_lower G ((h-1)/2) hc hn
  have hd : h-C.card ≤ (h-1)/2 := by omega
  obtain ⟨D,hpD,hD⟩ := exists_stableCore G (h-C.card) A
  have hCstable : StableCore G (h-C.card) C := by
    intro x hx
    exact lt_of_le_of_lt hd (hc x hx)
  have hCD : C ⊆ D := stableCore_survives G _ hpD C hCstable (peels_subset G _ hp)
  have hDC : D ⊆ C := by
    intro v hv
    by_contra hvC
    obtain ⟨u,hu,hna⟩ := outside_core_nonedge G _ hp hc (by omega) v
      (peels_subset G _ hpD hv) hvC
    have huv : u ≠ v := fun he => hvC (he ▸ hu)
    obtain ⟨x,hx,y,hy,hsmall⟩ := cross_nonedge_degree_small G h hfree hsat hend C D
      ⟨u,hu,v,hv,huv,hna⟩
    have hcl := terminal_core_clique G h hfree hsat hend C hc
    have hxdeg := clique_cutDegree G C hcl x hx
    have hydeg := hD y hy
    omega
  have he : D = C := Finset.Subset.antisymm hDC hCD
  simpa only [he] using hpD

/-- Conditional nonempty-core edge bound. The upper bound on core size
and the two graph-theoretic premises remain explicit. -/
theorem block_bound_nonempty_core (G : SimpleGraph V) (h : Nat)
    (hfree : CircumferenceLE G (h-1)) (hsat : LongNonedges G h)
    (hend : EndpointDegreeBound G h) (A C : Finset V)
    (hh : 5 ≤ h) (hA : h ≤ A.card) (hmax : A.card ≤ 17)
    (hp : Peels G ((h-1)/2) A C) (hc : StableCore G ((h-1)/2) C)
    (hn : C.Nonempty) (hu : C.card ≤ h-2) :
    edgeCount (G.induce (↑A : Set V)) ≤ blockUpper h (A.card-1) := by
  have hr := stableCore_card_lower G ((h-1)/2) hc hn
  exact block_bound_of_peeling G A C h hh hA hmax (by omega) hu
    (core_second_peeling G h hfree hsat hend A C hp hc hn)

end
#print axioms clique_cutDegree
#print axioms outside_core_nonedge
#print axioms core_second_peeling
#print axioms block_bound_nonempty_core
end Erdos580.Target35Kernel
