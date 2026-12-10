import Target35Kernel.KopylovCore
import Erdos580.CircumferenceWoodall

namespace Erdos580.Target35Kernel
open Erdos580 Screening

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A path with its two ends in prescribed sets, and with nonadjacent ends. -/
def CrossPath (G : SimpleGraph V) (C D : Finset V)
    {t : Nat} (ht : 0 < t) (z : Fin t → V) : Prop :=
  PathSequence G z ∧ z ⟨0,ht⟩ ∈ C ∧ z ⟨t-1,by omega⟩ ∈ D ∧
    ¬ G.Adj (z ⟨0,ht⟩) (z ⟨t-1,by omega⟩)

/-- The two graph-theoretic premises used in Luo's proof are explicit.
The first is supplied by saturation; the second is Kopylov's path lemma
combined with the absence of long cycles. Neither is assumed as an axiom. -/
def LongNonedges (G : SimpleGraph V) (h : Nat) : Prop :=
  ∀ x y : V, x ≠ y → ¬ G.Adj x y →
    ∃ (t : Nat) (ht : 0<t) (z : Fin t → V),
      h ≤ t ∧ PathSequence G z ∧ z ⟨0,ht⟩ = x ∧ z ⟨t-1,by omega⟩ = y

def EndpointDegreeBound (G : SimpleGraph V) (h : Nat) : Prop :=
  ∀ (t : Nat) (ht : 0<t) (z : Fin t → V), h ≤ t → PathSequence G z →
    cutDegree G (Finset.univ.image z) (z ⟨0,ht⟩) +
    cutDegree G (Finset.univ.image z) (z ⟨t-1,by omega⟩) < h

theorem crossPath_reverse (G : SimpleGraph V) (C D : Finset V)
    {t : Nat} (ht : 0<t) (z : Fin t → V)
    (hz : CrossPath G C D ht z) :
    CrossPath G D C ht (z ∘ reverseIndex) := by
  have hf : reverseIndex (⟨0,ht⟩ : Fin t) = ⟨t-1,by omega⟩ := by
    apply Fin.ext
    change t-1-0=t-1
    omega
  have hl : reverseIndex (⟨t-1,by omega⟩ : Fin t) = ⟨0,ht⟩ := by
    apply Fin.ext
    change t-1-(t-1)=0
    omega
  refine ⟨pathSequence_reverse G z hz.1,?_,?_,?_⟩
  · change z (reverseIndex ⟨0,ht⟩) ∈ D
    rw [hf]
    exact hz.2.2.1
  · change z (reverseIndex ⟨t-1,by omega⟩) ∈ C
    rw [hl]
    exact hz.2.1
  · change ¬ G.Adj (z (reverseIndex ⟨0,ht⟩)) (z (reverseIndex ⟨t-1,by omega⟩))
    rw [hf,hl]
    exact fun ha => hz.2.2.2 (G.symm ha)

theorem maximal_crossPath_right (G : SimpleGraph V) (h : Nat)
    (hfree : CircumferenceLE G (h-1)) (C D : Finset V)
    {t : Nat} (ht : 0<t) (htbig : h ≤ t) (z : Fin t → V)
    (hz : CrossPath G C D ht z)
    (hmax : ¬ ∃ q : Fin (t+1) → V, CrossPath G C D (by omega) q) :
    neighbors G (z ⟨t-1,by omega⟩) ∩ D ⊆ Finset.univ.image z := by
  classical
  intro w hw
  obtain ⟨hn,hwD⟩ := Finset.mem_inter.mp hw
  by_contra hout
  have hfresh : ∀ i, z i ≠ w := fun i he =>
    hout (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  obtain ⟨q,hq,hkeep,hend⟩ := pathSequence_append_keep G ht z hz.1 w hfresh
    ((mem_neighbors_iff G _ _).mp hn)
  have hfirst : q ⟨0,by omega⟩ = z ⟨0,ht⟩ := by
    have he : (⟨0,by omega⟩ : Fin (t+1)) = Fin.castSucc (⟨0,ht⟩ : Fin t) := Fin.ext rfl
    rw [he,hkeep]
  have hlast : q ⟨t+1-1,by omega⟩ = w := by
    have he : (⟨t+1-1,by omega⟩ : Fin (t+1)) = Fin.last t := by
      apply Fin.ext
      change t+1-1=t
      omega
    rw [he,hend]
  by_cases ha : G.Adj (z ⟨0,ht⟩) w
  · apply hfree (t+1) (by omega) (by omega)
    refine ⟨q,hq,?_⟩
    rw [hfirst,hlast]
    exact G.symm ha
  · apply hmax
    refine ⟨q,hq,?_,?_,?_⟩
    · rw [hfirst]
      exact hz.2.1
    · rw [hlast]
      exact hwD
    · rw [hfirst,hlast]
      exact ha

/-- Longest cross paths capture the relevant neighbors at both ends.
The remaining endpoint-degree lemma is an explicit hypothesis. -/
theorem cross_nonedge_degree_small (G : SimpleGraph V) (h : Nat)
    (hfree : CircumferenceLE G (h-1)) (hsat : LongNonedges G h)
    (hend : EndpointDegreeBound G h) (C D : Finset V)
    (hex : ∃ x ∈ C, ∃ y ∈ D, x ≠ y ∧ ¬ G.Adj x y) :
    ∃ x ∈ C, ∃ y ∈ D, cutDegree G C x + cutDegree G D y < h := by
  classical
  obtain ⟨x,hx,y,hy,hxy,hna⟩ := hex
  obtain ⟨s,hs,p,hsp,hp,hf,hl⟩ := hsat x y hxy hna
  let M := (Finset.range (Fintype.card V+1)).filter
    (fun t => ∃ (ht : 0<t) (z : Fin t → V), CrossPath G C D ht z)
  have hm : s ∈ M := by
    have hb := Fintype.card_le_of_injective p hp.1
    rw [Fintype.card_fin] at hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),hs,p,hp,?_,?_,?_⟩
    · rw [hf]; exact hx
    · rw [hl]; exact hy
    · rw [hf,hl]; exact hna
  let hM : M.Nonempty := ⟨s,hm⟩
  let t := M.max' hM
  have hst : s ≤ t := Finset.le_max' M s hm
  obtain ⟨_,ht,z,hz⟩ := Finset.mem_filter.mp (Finset.max'_mem M hM)
  have hmax : ¬ ∃ q : Fin (t+1) → V, CrossPath G C D (by omega) q := by
    rintro ⟨q,hq⟩
    have hb := Fintype.card_le_of_injective q hq.1.1
    rw [Fintype.card_fin] at hb
    have hqM : t+1 ∈ M := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),⟨by omega,q,hq⟩⟩
    have hh := Finset.le_max' M (t+1) hqM
    change t+1 ≤ t at hh
    omega
  have hR := maximal_crossPath_right G h hfree C D ht (by omega) z hz hmax
  have hrmax : ¬ ∃ q : Fin (t+1) → V, CrossPath G D C (by omega) q := by
    rintro ⟨q,hq⟩
    exact hmax ⟨q ∘ reverseIndex,crossPath_reverse G D C (by omega) q hq⟩
  have hL := maximal_crossPath_right G h hfree D C ht (by omega) (z ∘ reverseIndex)
    (crossPath_reverse G C D ht z hz) hrmax
  have he : reverseIndex (⟨t-1,by omega⟩ : Fin t) = ⟨0,ht⟩ := by
    apply Fin.ext
    change t-1-(t-1)=0
    omega
  have hsub : neighbors G (z ⟨0,ht⟩) ∩ C ⊆ Finset.univ.image z := by
    intro w hw
    have hw' : w ∈ neighbors G ((z ∘ reverseIndex) ⟨t-1,by omega⟩) ∩ C := by
      change w ∈ neighbors G (z (reverseIndex ⟨t-1,by omega⟩)) ∩ C
      rw [he]
      exact hw
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hL hw')
    exact Finset.mem_image.mpr ⟨reverseIndex i,Finset.mem_univ _,hi⟩
  have hbL : cutDegree G C (z ⟨0,ht⟩) ≤ cutDegree G (Finset.univ.image z) (z ⟨0,ht⟩) := by
    unfold cutDegree
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,hsub hw⟩
  have hbR : cutDegree G D (z ⟨t-1,by omega⟩) ≤ cutDegree G (Finset.univ.image z) (z ⟨t-1,by omega⟩) := by
    unfold cutDegree
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,hR hw⟩
  have hh := hend t ht z (by omega) hz.1
  refine ⟨z ⟨0,ht⟩, hz.2.1, z ⟨t-1,by omega⟩, hz.2.2.1, ?_⟩
  exact lt_of_le_of_lt (Nat.add_le_add hbL hbR) hh

theorem terminal_core_clique (G : SimpleGraph V) (h : Nat)
    (hfree : CircumferenceLE G (h-1)) (hsat : LongNonedges G h)
    (hend : EndpointDegreeBound G h) (C : Finset V)
    (hc : StableCore G ((h-1)/2) C) :
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  by_contra hna
  obtain ⟨u,hu,v,hv,hs⟩ := cross_nonedge_degree_small G h hfree hsat hend C C
    ⟨x,hx,y,hy,hxy,hna⟩
  have h1 := hc u hu
  have h2 := hc v hv
  omega

end
#print axioms crossPath_reverse
#print axioms maximal_crossPath_right
#print axioms cross_nonedge_degree_small
#print axioms terminal_core_clique
end Erdos580.Target35Kernel
