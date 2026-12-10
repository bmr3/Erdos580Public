import Erdos580.LeafExtension
import Erdos580.EdgeCounts
import Erdos580.Refutation
import Erdos580.TreeReduction
import Target35Kernel.Foundations

namespace Erdos580.Target35Kernel
open Erdos580
open scoped BigOperators

/-- The remaining normalized even-order obligations, for the literal
vertex statement and arbitrary target trees. -/
def NormalizedEvenOrders35 : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ 17 → NormalizedStatement k

theorem target35_of_normalized (h : NormalizedEvenOrders35) :
    ∀ n : Nat, 1 ≤ n → n ≤ 35 → Statement n := by
  intro n hn hlo
  by_cases h1 : n = 1
  · subst n
    exact statement_one
  have hk1 : 1 ≤ n/2 := by omega
  have hk2 : n/2 ≤ 17 := by omega
  have hh := even_of_normalized (n/2) (by omega) (h (n/2) hk1 hk2)
  by_cases he : n % 2 = 0
  · have heq : n = 2*(n/2) := by omega
    exact heq ▸ hh
  · have heq : n = 2*(n/2)+1 := by omega
    exact heq ▸ odd_of_even (n/2) hh

/-- The exact cut-degree identity with the sum on the exterior side,
which is the quantity used by the new profile certificates. -/
theorem normalized_exterior_degree_sum (G : SimpleGraph (Fin 34))
    (L : Finset (Fin 34))
    (hL : L.card = 17)
    (hdeg : ∀ x ∈ L, (neighbors G x).card = 17)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y) :
    2 * edgeCount (G.induce (L : Set (Fin 34))) +
      (∑ x ∈ Lᶜ, cutDegree G L x) = 289 := by
  have hh := (normalized_edge_counts G L 17 hL hdeg hind).1
  rw [cutSum_symm G L Lᶜ] at hh
  exact hh

#print axioms Erdos580.normalize_counterexample
#print axioms Erdos580.even_of_normalized
#print axioms Erdos580.odd_of_even
#print axioms Erdos580.normalized_edge_counts
#print axioms Erdos580.restore_leaves
#print axioms Erdos580.Refutation.sound
#print axioms target35_of_normalized
#print axioms normalized_exterior_degree_sum


/-- Count exactly the graph neighbors in the chosen labeling of L. -/
noncomputable def graphMask17 (G : SimpleGraph (Fin 34))
    (lab : Fin 17 → Fin 34) (s : Fin 34) : Fin 17 → Bool := by
  classical
  exact fun a => decide (G.Adj s (lab a))

theorem graphMask17_true (G : SimpleGraph (Fin 34))
    (lab : Fin 17 → Fin 34) (s : Fin 34) (a : Fin 17) :
    graphMask17 G lab s a = true ↔ G.Adj s (lab a) := by
  classical
  simp [graphMask17]

theorem graphMask17_card (G : SimpleGraph (Fin 34))
    (L : Finset (Fin 34)) (lab : Fin 17 → Fin 34) (s : Fin 34)
    (hi : Function.Injective lab)
    (hcover : ∀ x, x ∈ L ↔ ∃ a, lab a = x) :
    ((List.finRange 17).filter (graphMask17 G lab s)).length =
      cutDegree G L s := by
  classical
  let xs := (List.finRange 17).filter (graphMask17 G lab s)
  have hn : xs.Nodup := filter_nodup_plain _ _ (by decide +kernel)
  have he : xs.toFinset.image lab = neighbors G s ∩ L := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hq := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
      exact Finset.mem_inter.mpr
        ⟨(mem_neighbors_iff G s _).mpr ((graphMask17_true G lab s a).mp hq),
          (hcover _).mpr ⟨a,rfl⟩⟩
    · intro hx
      obtain ⟨a, rfl⟩ := (hcover x).mp (Finset.mem_inter.mp hx).2
      refine Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ?_, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange a,
        (graphMask17_true G lab s a).mpr
          ((mem_neighbors_iff G s _).mp (Finset.mem_inter.mp hx).1)⟩
  calc
    xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ = (xs.toFinset.image lab).card := (Finset.card_image_of_injective _ hi).symm
    _ = cutDegree G L s := by rw [he]; rfl

/-- Construct the graph host of the marked-core verifier with actual
neighbor lists, not external assumptions on lists or degrees. -/
noncomputable def actualHamiltonHost17 (G : SimpleGraph (Fin 34))
    (L : Finset (Fin 34)) (lab : Fin 17 → Fin 34)
    (hi : Function.Injective lab)
    (hcover : ∀ x, x ∈ L ↔ ∃ a, lab a = x)
    (hdeg : ∀ x ∈ L, (neighbors G x).card = 17)
    (hcycle : ∀ a b, cycle17 a b = true → G.Adj (lab a) (lab b))
    (hfree : ¬ ∃ g : Fin 17 → Fin 34, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G.Adj (g a) (g b))) :
    HamiltonHost17 (Fin 34) where
  adj := G.Adj
  lab := lab
  neighbors a := (Erdos580.neighbors G (lab a)).toList
  symm _ _ h := G.symm h
  injective _ _ h := hi h
  cycle := hcycle
  degree a := by
    refine ⟨Finset.nodup_toList _, ?_⟩
    rw [Finset.length_toList, hdeg _ ((hcover _).mpr ⟨a,rfl⟩)]
  neighbor a v hv := (mem_neighbors_iff G (lab a) v).mp (Finset.mem_toList.mp hv)
  avoid := hfree

/-- The high-reference exclusion for a genuinely normalized simple graph.
The cut-degree identity and all list lengths are derived here. -/
theorem graph_real13970_high_reference_exclusion (G : SimpleGraph (Fin 34))
    (L : Finset (Fin 34)) (lab : Fin 17 → Fin 34) (s : Fin 34)
    (hL : L.card = 17)
    (hi : Function.Injective lab)
    (hcover : ∀ x, x ∈ L ↔ ∃ a, lab a = x)
    (hdeg : ∀ x ∈ L, (neighbors G x).card = 17)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)
    (hcycle : ∀ a b, cycle17 a b = true → G.Adj (lab a) (lab b))
    (hs : s ∉ L)
    (hd : 12 ≤ cutDegree G L s)
    (hm : edgeCount (G.induce (L : Set (Fin 34))) ≤ 84)
    (hfree : ¬ ∃ g : Fin 17 → Fin 34, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G.Adj (g a) (g b))) : False := by
  classical
  let H := actualHamiltonHost17 G L lab hi hcover hdeg hcycle hfree
  let S := Lᶜ
  let ts := (S.erase s).toList
  let q := graphMask17 G lab
  have hsS : s ∈ S := Finset.mem_compl.mpr hs
  have hSc : S.card = 17 := by simp [S, Finset.card_compl, hL]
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
  exact real13970_reference12_density_exclusion H s ts (q s) q _ hm hns hst hnt
    (hds.symm ▸ hd) hp hq hlen htotal'

/-- Exact remaining arithmetic: a reference of degree at most eleven
must have degree at least eight, and a bound of 15-d on the remaining
sixteen degrees would exclude the entire remaining density range. -/
theorem real13970_low_degree_arithmetic (m d : Nat) (ds : List Nat)
    (hm : m ≤ 84) (hd : d ≤ 11) (hlen : ds.length = 16)
    (hmax : ∀ x ∈ ds, x ≤ d)
    (hbound : ∀ x ∈ ds, x ≤ 15-d)
    (htotal : 2*m + d + ds.sum = 289) : False := by
  have h1 := sum_le_length_mul ds d hmax
  have h2 := sum_le_length_mul ds (15-d) hbound
  rw [hlen] at h1 h2
  omega

#print axioms graphMask17_true
#print axioms graphMask17_card
#print axioms graph_real13970_high_reference_exclusion
#print axioms real13970_low_degree_arithmetic

end Erdos580.Target35Kernel
