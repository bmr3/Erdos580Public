import Erdos580.Basic
import Erdos548.Resolutions.Erdos548_192usd_21h

namespace Erdos580

/-- The local graph-embedding predicate agrees with the upstream Mathlib predicate. -/
theorem contains_iff_isContained {U V : Type*} (T : SimpleGraph U) (G : SimpleGraph V) :
    Contains G T ↔ T.IsContained G := by
  constructor
  · rintro ⟨f,hf,ha⟩
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    intro u v huv
    exact ha huv
  · rintro ⟨f⟩
    refine ⟨f,f.injective,?_⟩
    intro u v h
    exact f.toHom.map_adj h

/-- The full strict-density Erdős–Sós implication, using the pinned external
    proof, rather than an axiom or the weaker benchmark threshold. -/
theorem tree_free_edge_bound {U V : Type} [Fintype U] [Fintype V]
    (T : SimpleGraph U) (hT : T.IsTree) (ht : 2 ≤ Fintype.card U)
    (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hfree : ¬ Contains G T) :
    2 * G.edgeSet.ncard ≤ (Fintype.card U - 2) * Fintype.card V := by
  apply Erdos548.tree_free_edge_bound T hT ht G hn
  intro h
  exact hfree ((contains_iff_isContained T G).mpr h)

theorem contains_of_dense (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin t)) (hT : T.IsTree)
    (hd : (t-2)*n < 2*G.edgeSet.ncard) : Contains G T := by
  by_contra h
  have hb := tree_free_edge_bound T hT (by simpa using ht) G (by simpa using hn) h
  simp only [Fintype.card_fin] at hb
  omega

/-- Lower bound on internal edges from the full-host edge count identity.
    The strict +1 refinement needs the separate equality theorem. -/
theorem lower_m_nonstrict (k m : Nat) (hk : 2 ≤ k)
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k))
    (hT : T.IsTree) (habs : ¬ Contains G T)
    (hcount : m + G.edgeSet.ncard = k*k) : 2*k ≤ m := by
  have hb := tree_free_edge_bound T hT (by simpa using hk) G
    (by simp only [Fintype.card_fin]; omega) habs
  simp only [Fintype.card_fin] at hb
  have hsub : k-2+2=k := by omega
  nlinarith only [hb,hcount,hsub]

#print axioms Erdos548.tree_free_edge_bound
#print axioms contains_iff_isContained
#print axioms tree_free_edge_bound
#print axioms contains_of_dense
#print axioms lower_m_nonstrict
end Erdos580
