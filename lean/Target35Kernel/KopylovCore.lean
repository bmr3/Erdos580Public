import Target35Kernel.KopylovPeeling

namespace Erdos580.Target35Kernel
open Erdos580

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A terminal set for deletion of vertices of degree at most d.
The empty set is permitted. -/
def StableCore (G : SimpleGraph V) (d : Nat) (A : Finset V) : Prop :=
  ∀ x ∈ A, d < cutDegree G A x

theorem cutDegree_mono_set (G : SimpleGraph V) {A B : Finset V}
    (h : A ⊆ B) (x : V) : cutDegree G A x ≤ cutDegree G B x := by
  unfold cutDegree
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hyN,hyA⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_inter.mpr ⟨hyN,h hyA⟩

theorem peels_subset (G : SimpleGraph V) (d : Nat)
    {A B : Finset V} (hp : Peels G d A B) : B ⊆ A := by
  induction hp with
  | stop A => exact fun _ h => h
  | @step A B x hx hd hp ih =>
    intro y hy
    exact Finset.mem_insert_of_mem (ih hy)

theorem stableCore_survives (G : SimpleGraph V) (d : Nat)
    {A B : Finset V} (hp : Peels G d A B) :
    ∀ C : Finset V, StableCore G d C → C ⊆ A → C ⊆ B := by
  induction hp with
  | stop A =>
    intro C hc hs
    exact hs
  | @step A B x hx hd hp ih =>
    intro C hc hs
    have hxC : x ∉ C := by
      intro hm
      have hle : cutDegree G C x ≤ cutDegree G (insert x A) x :=
        cutDegree_mono_set G hs x
      have he : cutDegree G (insert x A) x = cutDegree G A x := by
        classical
        rw [cutDegree_eq_sum, Finset.sum_insert hx, cutDegree_eq_sum]
        simp
      rw [he] at hle
      have hh := hc x hm
      omega
    apply ih C hc
    intro y hy
    rcases Finset.mem_insert.mp (hs hy) with he | hm
    · subst y
      exact (hxC hy).elim
    · exact hm

/-- Existence of a terminal core by finite deletion. -/
theorem exists_stableCore (G : SimpleGraph V) (d : Nat) (A : Finset V) :
    ∃ B, Peels G d A B ∧ StableCore G d B := by
  classical
  induction A using Finset.eraseInduction with
  | _ A ih =>
    by_cases h : StableCore G d A
    · exact ⟨A,Peels.stop A,h⟩
    · unfold StableCore at h
      push_neg at h
      obtain ⟨x,hx,hd⟩ := h
      obtain ⟨B,hp,hstable⟩ := ih x hx
      have hle : cutDegree G (A.erase x) x ≤ d :=
        (cutDegree_mono_set G (Finset.erase_subset x A) x).trans hd
      refine ⟨B,?_,hstable⟩
      have hs := Peels.step x (Finset.notMem_erase x A) hle hp
      simpa only [Finset.insert_erase hx] using hs

theorem stableCore_unique (G : SimpleGraph V) (d : Nat)
    {A B C : Finset V} (hb : Peels G d A B) (hc : Peels G d A C)
    (hsb : StableCore G d B) (hsc : StableCore G d C) : B = C := by
  exact Finset.Subset.antisymm
    (stableCore_survives G d hc B hsb (peels_subset G d hb))
    (stableCore_survives G d hb C hsc (peels_subset G d hc))

theorem stableCore_card_lower (G : SimpleGraph V) (d : Nat)
    {B : Finset V} (hs : StableCore G d B) (hn : B.Nonempty) :
    d+2 ≤ B.card := by
  obtain ⟨x,hx⟩ := hn
  have hsub : neighbors G x ∩ B ⊆ B.erase x := by
    intro y hy
    obtain ⟨hN,hB⟩ := Finset.mem_inter.mp hy
    refine Finset.mem_erase.mpr ⟨?_,hB⟩
    intro he
    subst y
    exact G.irrefl ((mem_neighbors_iff G x x).mp hN)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hle
  have hd := hs x hx
  unfold cutDegree at hd
  omega

/-- Empty-core alternative of Kopylov, with the structural premise explicit. -/
theorem block_bound_empty_core (G : SimpleGraph V) (A : Finset V)
    (h : Nat) (hh : 5 ≤ h) (hn : h ≤ A.card) (hmax : A.card ≤ 17)
    (hp : Peels G ((h-1)/2) A ∅) :
    edgeCount (G.induce (↑A : Set V)) ≤ blockUpper h (A.card-1) := by
  let r := h-(h-1)/2
  have hr : r ≤ A.card := by dsimp [r]; omega
  obtain ⟨B,hB,hpB⟩ := peels_prefix G _ hp r (by simp) hr
  apply block_bound_of_peeling G A B h hh hn hmax
  · rw [hB]
  · rw [hB]
    dsimp [r]
    omega
  · have he : h-B.card = (h-1)/2 := by rw [hB]; dsimp [r]; omega
    rw [he]
    exact hpB

end
#print axioms cutDegree_mono_set
#print axioms peels_subset
#print axioms stableCore_survives
#print axioms exists_stableCore
#print axioms stableCore_unique
#print axioms stableCore_card_lower
#print axioms block_bound_empty_core
end Erdos580.Target35Kernel
