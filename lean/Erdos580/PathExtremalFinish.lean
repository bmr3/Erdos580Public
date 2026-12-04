import Erdos580.PathExtremalSeven
import Erdos580.PathExtremalPeeling
import Erdos580.NearCliqueSeven

namespace Erdos580

/-- Exact order-13 extremal dichotomy, by elementary structural arguments.
No external extremal theorem is assumed. -/
theorem dense13_path9_or_split_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V = 13) (hm : 38 ≤ edgeCount G) :
    (∃ p : Fin 9 → V, PathSequence G p) ∨
    ∃ C : Finset V, C.card = 8 ∧ Cᶜ.card = 5 ∧
      (∀ x ∈ C, ∀ y ∉ C, ¬ G.Adj x y) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, x ≠ y → G.Adj x y) ∧
      edgeCount G = 38 := by
  classical
  by_cases hp : ∃ p : Fin 9 → V, PathSequence G p
  · exact Or.inl hp
  right
  by_cases h8 : ∃ p : Fin 8 → V, CycleSequence G (by decide) p
  · obtain ⟨z,hz⟩ := h8
    exact p9_free_cycle8_clique_partition G hn hm hp z hz
  · exfalso
    by_cases h7 : ∃ p : Fin 7 → V, CycleSequence G (by decide) p
    · obtain ⟨z,hz⟩ := h7
      have hs := p9_c8_free_cycle7_dense_structure G hn hm hp h8 z hz
      dsimp only at hs
      obtain ⟨_,_,hd,w,hw,hwa⟩ := hs
      have hc : (Finset.univ.image z).card = 7 := by
        rw [Finset.card_image_of_injective _ hz.1.1]
        simp
      exact h8 (cycle8_of_near_clique_and_exterior G _ hc hd w hw hwa)
    · have hh := p9_c7_c8_free_edges_le36 G hn hp h7 h8
      omega

#print axioms dense13_path9_or_split_cliques
end Erdos580
