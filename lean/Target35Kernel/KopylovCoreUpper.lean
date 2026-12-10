import Target35Kernel.KopylovSecondPeel
import Mathlib.Data.Fintype.EquivFin

namespace Erdos580.Target35Kernel
open Erdos580

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A clique of at least h vertices contradicts the short-cycle assumption.
Use a bijective enumeration, so every cycle vertex is distinct. -/
theorem clique_card_lt_circumference_threshold (G : SimpleGraph V) (h : Nat)
    (hh : 3 ≤ h) (hf : CircumferenceLE G (h-1)) (C : Finset V)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    C.card < h := by
  classical
  by_contra hnot
  have hbig : h ≤ C.card := by omega
  have hp : 0 < C.card := by omega
  let e : Fin C.card ≃ (↥C) := (Finset.equivFinOfCardEq (s := C) rfl).symm
  let z : Fin C.card → V := fun i => (e i).val
  have hz : Function.Injective z := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hadj : ∀ i j : Fin C.card, i ≠ j → G.Adj (z i) (z j) := by
    intro i j hij
    exact hc _ (e i).property _ (e j).property (fun he => hij (hz he))
  apply hf C.card hp (by omega)
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · intro i j hij
    apply hadj
    intro he
    subst j
    omega
  · apply hadj
    intro he
    have he' : C.card-1=0 := congrArg Fin.val he
    omega

/-- The upper bound r ≤ h-2 follows from the second peeling and minimum
degree two on the whole graph. No additional structural premise is needed. -/
theorem nonempty_core_card_upper (G : SimpleGraph V) (h : Nat)
    (hh : 5 ≤ h) (horder : h ≤ Fintype.card V)
    (hfree : CircumferenceLE G (h-1)) (hsat : LongNonedges G h)
    (hend : EndpointDegreeBound G h)
    (hmin : ∀ x : V, 2 ≤ cutDegree G Finset.univ x)
    (C : Finset V) (hp : Peels G ((h-1)/2) Finset.univ C)
    (hc : StableCore G ((h-1)/2) C) (hn : C.Nonempty) :
    C.card ≤ h-2 := by
  classical
  have hcl := terminal_core_clique G h hfree hsat hend C hc
  have hr := clique_card_lt_circumference_threshold G h (by omega) hfree C hcl
  by_contra hnot
  have hd : h-C.card = 1 := by omega
  have hp2 := core_second_peeling G h hfree hsat hend Finset.univ C hp hc hn
  rw [hd] at hp2
  have hs : StableCore G 1 (Finset.univ : Finset V) := by
    intro x hx
    exact lt_of_lt_of_le (by decide : 1 < 2) (hmin x)
  have hsub := stableCore_survives G 1 hp2 Finset.univ hs (fun _ hx => hx)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ] at hcard
  omega

/-- The numerical Kopylov bound on the whole vertex set, with exactly
the long-nonedge and endpoint-degree premises still explicit. -/
theorem saturated_block_bound (G : SimpleGraph V) (h : Nat)
    (hh : 5 ≤ h) (horder : h ≤ Fintype.card V) (hmax : Fintype.card V ≤ 17)
    (hfree : CircumferenceLE G (h-1)) (hsat : LongNonedges G h)
    (hend : EndpointDegreeBound G h)
    (hmin : ∀ x : V, 2 ≤ cutDegree G Finset.univ x) :
    edgeCount (G.induce (↑(Finset.univ : Finset V) : Set V)) ≤
      blockUpper h (Fintype.card V-1) := by
  classical
  obtain ⟨C,hp,hc⟩ := exists_stableCore G ((h-1)/2) Finset.univ
  have ha : h ≤ (Finset.univ : Finset V).card := by simpa using horder
  have hb : (Finset.univ : Finset V).card ≤ 17 := by simpa using hmax
  by_cases he : C = ∅
  · subst C
    simpa only [Finset.card_univ] using block_bound_empty_core G Finset.univ h hh ha hb hp
  · have hn : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    have hu := nonempty_core_card_upper G h hh horder hfree hsat hend hmin C hp hc hn
    simpa only [Finset.card_univ] using
      block_bound_nonempty_core G h hfree hsat hend Finset.univ C hh ha hb hp hc hn hu

end
#print axioms clique_card_lt_circumference_threshold
#print axioms nonempty_core_card_upper
#print axioms saturated_block_bound
end Erdos580.Target35Kernel
