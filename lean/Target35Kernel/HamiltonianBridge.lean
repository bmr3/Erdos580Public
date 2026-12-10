import Target35Kernel.GraphBridge
import Target35Kernel.MaskCoverage

namespace Erdos580.Target35Kernel
open Erdos580
open scoped BigOperators

/-- Choose the maximum exterior neighborhood inside the proof, and derive
all degree counts from the graph. The only remaining profile premise is
universal low-reference coverage. -/
theorem graph_real13970_all_reference_exclusion
    (hlow : ∀ p : Fin 17 → Bool, 8 ≤ ((List.finRange 17).filter p).length →
      ((List.finRange 17).filter p).length ≤ 11 →
      GoodRef17 ((List.finRange 17).filter p))
    (G : SimpleGraph (Fin 34))
    (L : Finset (Fin 34)) (lab : Fin 17 → Fin 34)
    (hL : L.card = 17)
    (hi : Function.Injective lab)
    (hcover : ∀ x, x ∈ L ↔ ∃ a, lab a = x)
    (hdeg : ∀ x ∈ L, (neighbors G x).card = 17)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)
    (hcycle : ∀ a b, cycle17 a b = true → G.Adj (lab a) (lab b))
    (hm : edgeCount (G.induce (L : Set (Fin 34))) ≤ 84)
    (hfree : ¬ ∃ g : Fin 17 → Fin 34, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G.Adj (g a) (g b))) : False := by
  classical
  let H := actualHamiltonHost17 G L lab hi hcover hdeg hcycle hfree
  let S := Lᶜ
  have hSc : S.card = 17 := by simp [S, Finset.card_compl, hL]
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_max_image S (cutDegree G L) hSnon
  have hs : s ∉ L := Finset.mem_compl.mp hsS
  let ts := (S.erase s).toList
  let q := graphMask17 G lab
  have hlen : ts.length = 16 := by
    change (S.erase s).toList.length = 16
    rw [Finset.length_toList, Finset.card_erase_of_mem hsS, hSc]
  have hmem : ∀ a, lab a ∈ L := fun a => (hcover _).mpr ⟨a,rfl⟩
  have hns : ∀ a, H.lab a ≠ s := by
    intro a he
    exact hs (he ▸ hmem a)
  have hst : ∀ t ∈ ts, s ≠ t := by
    intro t ht
    exact Ne.symm (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).1
  have hnt : ∀ t ∈ ts, ∀ a, H.lab a ≠ t := by
    intro t ht a he
    have hn : t ∉ L := Finset.mem_compl.mp
      (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).2
    exact hn (he ▸ hmem a)
  have hds := graphMask17_card G L lab s hi hcover
  have hp : ∀ a, q s a = true → H.adj s (H.lab a) :=
    fun a h => (graphMask17_true G lab s a).mp h
  have hq : ∀ t ∈ ts, ∀ a, q t a = true → H.adj t (H.lab a) :=
    fun t _ a h => (graphMask17_true G lab t a).mp h
  have hsum : (ts.map (fun t => ((List.finRange 17).filter (q t)).length)).sum =
      ∑ t ∈ S.erase s, cutDegree G L t := by
    change ((S.erase s).toList.map
      (fun t => ((List.finRange 17).filter (q t)).length)).sum = _
    rw [Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro t _
    exact graphMask17_card G L lab t hi hcover
  have htotal := normalized_exterior_degree_sum G L hL hdeg hind
  have he := Finset.add_sum_erase S (fun t => cutDegree G L t) hsS
  have htotal' : 2 * edgeCount (G.induce (L : Set (Fin 34))) +
      ((List.finRange 17).filter (q s)).length +
      (ts.map (fun t => ((List.finRange 17).filter (q t)).length)).sum = 289 := by
    rw [hds, hsum, Nat.add_assoc, he]
    exact htotal
  have hmax' : ∀ t ∈ ts, ((List.finRange 17).filter (q t)).length ≤
      ((List.finRange 17).filter (q s)).length := by
    intro t ht
    have htS : t ∈ S := (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).2
    change ((List.finRange 17).filter (graphMask17 G lab t)).length ≤
      ((List.finRange 17).filter (graphMask17 G lab s)).length
    rw [graphMask17_card G L lab t hi hcover, graphMask17_card G L lab s hi hcover]
    exact hmax t htS
  exact real13970_all_reference_exclusion hlow H s ts (q s) q _ hm hns hst hnt
    hp hq hmax' hlen htotal'

#print axioms graph_real13970_all_reference_exclusion
end Erdos580.Target35Kernel
