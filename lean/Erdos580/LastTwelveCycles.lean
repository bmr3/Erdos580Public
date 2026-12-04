import Erdos580.SpiderCycleSelection
import Erdos580.ExteriorShortArms

namespace Erdos580
open GraphConnection
open scoped BigOperators

private theorem proper12_of_chord {V : Type*} (G : SimpleGraph V)
    (z : Fin 12 → V) (hz : CycleSequence G (by decide) z)
    (i : Fin 12) (hi : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 6 ∧ i ≠ 11)
    (ha : G.Adj (z 0) (z i)) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ c≤11 ∧ CycleSequence G hc p := by
  have hlast : G.Adj (z (11 : Fin 12)) (z 0) := hz.2
  fin_cases i
  · exact False.elim (hi.1 rfl)
  · exact False.elim (hi.2.1 rfl)
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<11) z hz
      2 0 ha hlast (![0,11,10,9,8,7,6,5,4,3,2] : Fin 11 → Fin 12) (by native_decide)
    exact ⟨11,by decide,p,by decide,by decide,hp⟩
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<10) z hz
      3 0 ha hlast (![0,11,10,9,8,7,6,5,4,3] : Fin 10 → Fin 12) (by native_decide)
    exact ⟨10,by decide,p,by decide,by decide,hp⟩
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<9) z hz
      4 0 ha hlast (![0,11,10,9,8,7,6,5,4] : Fin 9 → Fin 12) (by native_decide)
    exact ⟨9,by decide,p,by decide,by decide,hp⟩
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<8) z hz
      5 0 ha hlast (![0,11,10,9,8,7,6,5] : Fin 8 → Fin 12) (by native_decide)
    exact ⟨8,by decide,p,by decide,by decide,hp⟩
  · exact False.elim (hi.2.2.1 rfl)
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<8) z hz
      7 0 ha hlast (![0,1,2,3,4,5,6,7] : Fin 8 → Fin 12) (by native_decide)
    exact ⟨8,by decide,p,by decide,by decide,hp⟩
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<9) z hz
      8 0 ha hlast (![0,1,2,3,4,5,6,7,8] : Fin 9 → Fin 12) (by native_decide)
    exact ⟨9,by decide,p,by decide,by decide,hp⟩
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<10) z hz
      9 0 ha hlast (![0,1,2,3,4,5,6,7,8,9] : Fin 10 → Fin 12) (by native_decide)
    exact ⟨10,by decide,p,by decide,by decide,hp⟩
  · obtain ⟨p,hp⟩ := chord_layout_sound G (by decide : 0<12) (by decide : 0<11) z hz
      10 0 ha hlast (![0,1,2,3,4,5,6,7,8,9,10] : Fin 11 → Fin 12) (by native_decide)
    exact ⟨11,by decide,p,by decide,by decide,hp⟩
  · exact False.elim (hi.2.2.2 rfl)

/-- At density 36 a Hamilton cycle of order 12 can be shortened to
a proper cycle of length at least eight. Only the three cyclic
neighbors at shifts 1, 6, and 11 could otherwise be present. -/
theorem hamilton12_has_proper_long_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=12) (hm : 36≤edgeCount G)
    (z : Fin 12 → V) (hz : CycleSequence G (by decide) z) :
    ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ c≤11 ∧ CycleSequence G hc p := by
  classical
  by_contra hfree
  have hzsurj : Function.Surjective z :=
    ((Fintype.bijective_iff_injective_and_card z).mpr ⟨hz.1.1,by simp [hn]⟩).2
  have hcap : ∀ x : V, (neighbors G x).card≤3 := by
    intro x
    obtain ⟨i,rfl⟩ := hzsurj x
    let q := z ∘ cycleShift i
    have hq : CycleSequence G (by decide : 0<12) q := cycleSequence_rotate G (by decide) z hz i
    have hq0 : q 0=z i := by
      change z (cycleShift i ⟨0,by decide⟩)=z i
      rw [cycleShift_zero i (by decide)]
    have hqsurj : Function.Surjective q :=
      hzsurj.comp (((Fintype.bijective_iff_injective_and_card (cycleShift i)).mpr
        ⟨cycleShift_injective i,rfl⟩).2)
    have hsub : neighbors G (z i) ⊆ ({1,6,11} : Finset (Fin 12)).image q := by
      intro v hv
      obtain ⟨j,rfl⟩ := hqsurj v
      have ha : G.Adj (q 0) (q j) := by
        rw [hq0]
        exact (mem_neighbors_iff G _ _).mp hv
      have hj0 : j≠0 := fun h => ha.ne (congrArg q h.symm)
      have hj : j∈({1,6,11} : Finset (Fin 12)) := by
        by_contra h
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
        exact hfree (proper12_of_chord G q hq j ⟨hj0,h.1,h.2.1,h.2.2⟩ ha)
      exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
    have hh := Finset.card_le_card hsub
    have h3 : (({1,6,11} : Finset (Fin 12)).image q).card≤3 :=
      Finset.card_image_le.trans (by decide)
    exact hh.trans h3
  have hsum : (∑ x : V, (neighbors G x).card)≤36 := by
    calc
      _ ≤ ∑ _x : V, 3 := Finset.sum_le_sum (fun x _ => hcap x)
      _ = 36 := by simp [hn]
  have hh : (∑ x : V, (neighbors G x).card)=2*edgeCount G := by
    simp only [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  omega

theorem cycle12_at36 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=12) (hm : 36≤edgeCount G) :
    (∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ c≤11 ∧ CycleSequence G hc p) ∨
    (∃ p : Fin 7 → V, CycleSequence G (by decide) p ∧
      ¬ ∃ q : Fin 8 → V, CycleSequence G (by decide) q) := by
  classical
  by_cases h : ∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ CycleSequence G hc p
  · left
    obtain ⟨c,hc,p,h8,hp⟩ := h
    have hb := Fintype.card_le_of_injective p hp.1.1
    rw [Fintype.card_fin,hn] at hb
    by_cases h11 : c≤11
    · exact ⟨c,hc,p,h8,h11,hp⟩
    · have he : c=12 := by omega
      subst c
      exact hamilton12_has_proper_long_cycle G hn hm p hp
  · right
    obtain ⟨c,hc,p,h7,hp⟩ := long_cycle_of_dense G 6 (by omega) (by rw [hn]; omega)
    have he : c=7 := by
      by_contra hn
      exact h ⟨c,hc,p,by omega,hp⟩
    subst c
    exact ⟨p,hp,fun ⟨q,hq⟩ => h ⟨8,by decide,q,by decide,hq⟩⟩

#print axioms hamilton12_has_proper_long_cycle
#print axioms cycle12_at36
end Erdos580
