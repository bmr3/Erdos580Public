import Erdos580.GraphConnection
import Erdos580.Normalization

namespace Erdos580.GraphConnection

def allCodes : Finset Nat := (Finset.range 79).erase 0

theorem edgeCode_symm (u v : Fin 13) : edgeCode u v = edgeCode v u := by
  unfold edgeCode
  rw [min_comm u.val v.val, max_comm u.val v.val]

set_option maxHeartbeats 0 in
theorem edgeCode_unique : ∀ u v x y : Fin 13, u ≠ v → x ≠ y →
    edgeCode u v = edgeCode x y →
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by native_decide

theorem edgeCode_bounds : ∀ u v : Fin 13, u ≠ v → edgeCode u v ∈ allCodes := by
  native_decide

def codeOfEdge : Sym2 (Fin 13) → Nat := Sym2.lift ⟨edgeCode, edgeCode_symm⟩

@[simp] theorem codeOfEdge_mk (u v : Fin 13) :
    codeOfEdge (Sym2.mk (u,v)) = edgeCode u v := rfl

theorem code_injective_nonDiag (e f : Sym2 (Fin 13))
    (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
    (h : codeOfEdge e = codeOfEdge f) : e = f := by
  refine Sym2.inductionOn₂ e f ?_ he hf h
  intro u v x y hu hx hc
  have huv : u ≠ v := fun h => hu (Sym2.mk_isDiag_iff.mpr h)
  have hxy : x ≠ y := fun h => hx (Sym2.mk_isDiag_iff.mpr h)
  change edgeCode u v = edgeCode x y at hc
  rcases edgeCode_unique u v x y huv hxy hc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · subst x; subst y; rfl
  · subst x; subst y
    apply Sym2.mk_eq_mk_iff.mpr
    exact Or.inr rfl

theorem code_mem_all (e : Sym2 (Fin 13)) : ¬ e.IsDiag → codeOfEdge e ∈ allCodes := by
  refine Sym2.inductionOn e ?_
  intro u v huv
  exact edgeCode_bounds u v (fun h => huv (Sym2.mk_isDiag_iff.mpr h))

noncomputable def edgeCodes (G : SimpleGraph (Fin 13)) : Finset Nat := by
  classical
  exact G.edgeFinset.image codeOfEdge

theorem edgeCodes_card (G : SimpleGraph (Fin 13)) : (edgeCodes G).card = edgeCount G := by
  classical
  unfold edgeCodes edgeCount
  apply Finset.card_image_of_injOn
  intro e he f hf h
  exact code_injective_nonDiag e f (G.not_isDiag_of_mem_edgeFinset he)
    (G.not_isDiag_of_mem_edgeFinset hf) h

theorem edgeCodes_subset (G : SimpleGraph (Fin 13)) : edgeCodes G ⊆ allCodes := by
  classical
  intro i hi
  change i ∈ G.edgeFinset.image codeOfEdge at hi
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  exact code_mem_all e (G.not_isDiag_of_mem_edgeFinset he)

theorem adj_of_edgeCode_mem (G : SimpleGraph (Fin 13)) (u v : Fin 13)
    (hne : u ≠ v) (h : edgeCode u v ∈ edgeCodes G) : G.Adj u v := by
  classical
  change edgeCode u v ∈ G.edgeFinset.image codeOfEdge at h
  obtain ⟨e,he,hc⟩ := Finset.mem_image.mp h
  have hEq : e = Sym2.mk (u,v) :=
    code_injective_nonDiag e _ (G.not_isDiag_of_mem_edgeFinset he)
      (fun h => hne (Sym2.mk_isDiag_iff.mp h)) (by simpa using hc)
  rw [hEq] at he
  simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he

def HasFixed (G : SimpleGraph (Fin 13)) (fixed : Finset Nat) : Prop :=
  ∀ u v : Fin 13, u ≠ v → edgeCode u v ∈ fixed → G.Adj u v

noncomputable def selected (G : SimpleGraph (Fin 13)) (fixed : Finset Nat) : Finset Nat :=
  edgeCodes G \ fixed

theorem selected_subset (G : SimpleGraph (Fin 13)) (fixed : Finset Nat) :
    selected G fixed ⊆ allCodes \ fixed := by
  intro x hx
  have hh := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨edgeCodes_subset G hh.1,hh.2⟩

theorem selected_size (G : SimpleGraph (Fin 13)) (fixed : Finset Nat)
    (m c : Nat) (hm : m ≤ edgeCount G) (hc : fixed.card = c) :
    m-c ≤ (selected G fixed).card := by
  have hsum := Finset.card_sdiff_add_card_inter (edgeCodes G) fixed
  have hle : (edgeCodes G ∩ fixed).card ≤ fixed.card := by
    apply Finset.card_le_card
    intro x hx
    exact (Finset.mem_inter.mp hx).2
  rw [edgeCodes_card] at hsum
  unfold selected
  omega

theorem selected_supports (G : SimpleGraph (Fin 13)) (fixed : Finset Nat)
    (hfix : HasFixed G fixed) : Supports G fixed (selected G fixed) := by
  intro u v hne hm
  rcases Finset.mem_union.mp hm with hf | hs
  · exact hfix u v hne hf
  · exact adj_of_edgeCode_mem G u v hne (Finset.mem_sdiff.mp hs).1

/-- Derive a genuine labeled graph exclusion from a checked constraint refutation. -/
theorem no_labeled_graph_of_certificate
    (G : SimpleGraph (Fin 13)) (core : List (Nat × Nat)) (c m : Nat)
    (fixed U : Finset Nat) (hU : U = allCodes \ fixed) (hc : fixed.card = c)
    (no_graph : ∀ X : Finset Nat, X ⊆ U → m-c ≤ X.card →
      Supports G fixed X → Absent G core c → False)
    (hm : m ≤ edgeCount G) (hfix : HasFixed G fixed)
    (ha : Absent G core c) : False := by
  apply no_graph (selected G fixed)
  · rw [hU]
    exact selected_subset G fixed
  · exact selected_size G fixed m c hm hc
  · exact selected_supports G fixed hfix
  · exact ha

#print axioms code_injective_nonDiag
#print axioms edgeCodes_card
#print axioms no_labeled_graph_of_certificate
end Erdos580.GraphConnection
