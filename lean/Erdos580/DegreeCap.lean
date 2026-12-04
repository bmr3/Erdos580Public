import Erdos580.ExternalVertex
import Erdos580.MarkedLeaves

namespace Erdos580

/-- Embedding the core in L plus one external vertex suffices whenever that
vertex has enough neighbors in L for all leaves of its possible parent.
The parent map is arbitrary on core vertices; only omitted leaves matter. -/
theorem contains_of_external_core {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (L : Finset V) (s : V) (hs : s ∉ L)
    (parent : W → W) (lam : Nat)
    (hparent : ∀ x, x ∉ A → parent x ∈ A ∧ ∀ y, T.Adj x y → y=parent x)
    (hleaves : ∀ p ∈ A, (Finset.univ.filter
      (fun x => x ∉ A ∧ parent x=p)).card ≤ lam)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hgood : A.card-1+lam ≤ cutDegree G L s)
    (hc : Contains (G.induce ((insert s L : Finset V) : Set V))
      (T.induce (A : Set W))) : Contains G T := by
  classical
  obtain ⟨f,hfi,hfa⟩ := hc
  let g : W → V := fun w => if hw : w ∈ A then (f ⟨w,hw⟩).val else s
  have hg : ∀ w (hw : w ∈ A), g w=(f ⟨w,hw⟩).val := by
    intro w hw
    simp [g,hw]
  have hgi : Set.InjOn g (A : Set W) := by
    intro u hu v hv he
    change u ∈ A at hu
    change v ∈ A at hv
    rw [hg u hu,hg v hv] at he
    exact congrArg Subtype.val (hfi (Subtype.ext he))
  have hga : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v → G.Adj (g u) (g v) := by
    intro u hu v hv huv
    rw [hg u hu,hg v hv]
    exact hfa (show (T.induce (A : Set W)).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv)
  have hgK : ∀ u ∈ A, g u ∈ insert s L := by
    intro u hu
    rw [hg u hu]
    exact (f ⟨u,hu⟩).property
  by_cases hex : ∃ p ∈ A, g p=s
  · obtain ⟨p,hp,hps⟩ := hex
    let D := Finset.univ.filter (fun x : W => x ∉ A ∧ parent x=p)
    let B := A ∪ D
    let M := A.erase p ∪ D
    have hD : D.card ≤ lam := hleaves p hp
    have hM : M.card ≤ A.card-1+lam := by
      have h := Finset.card_union_le (A.erase p) D
      rw [Finset.card_erase_of_mem hp] at h
      change (A.erase p ∪ D).card ≤ _
      omega
    have hAB : A ⊆ B := Finset.subset_union_left
    apply contains_of_marked_leaf_block G T A B M L g hAB hgi hga
    · intro u hu hul
      have hne : u ≠ p := by
        intro he
        subst u
        exact hs (hps ▸ hul)
      exact Finset.mem_union_left D (Finset.mem_erase.mpr ⟨hne,hu⟩)
    · intro x hxB hxA
      rcases Finset.mem_union.mp hxB with hx | hx
      · exact False.elim (hxA hx)
      · exact Finset.mem_union_right _ hx
    · intro x hxB hxA
      have hxD : x ∈ D := by
        rcases Finset.mem_union.mp hxB with hx | hx
        · exact False.elim (hxA hx)
        · exact hx
      have hp' := (Finset.mem_filter.mp hxD).2.2
      refine ⟨p,hp,?_,?_⟩
      · intro y hxy
        exact ((hparent x hxA).2 y hxy).trans hp'
      · rw [hps]
        exact hM.trans hgood
    · intro x hxB
      have hxA : x ∉ A := fun hx => hxB (hAB hx)
      obtain ⟨hq,hunique⟩ := hparent x hxA
      refine ⟨parent x,hq,hunique,?_⟩
      have hne : parent x ≠ p := by
        intro he
        apply hxB
        exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxA,he⟩)
      have hqne : g (parent x) ≠ s := by
        intro he
        exact hne (hgi hq hp (he.trans hps.symm))
      rcases Finset.mem_insert.mp (hgK _ hq) with he | he
      · exact False.elim (hqne he)
      · exact hdeg _ he
  · apply restore_leaves G T A g
    refine ⟨hgi,hga,?_⟩
    intro x hx
    obtain ⟨hp,hu⟩ := hparent x hx
    refine ⟨parent x,hp,hu,?_⟩
    rcases Finset.mem_insert.mp (hgK _ hp) with he | he
    · exact False.elim (hex ⟨_,hp,he⟩)
    · exact hdeg _ he

/-- Lemma 4.1 without the equality refinement: the density threshold uses
floor(.../2)+1, not ceil(.../2). This is a safe conservative cap and
does not invoke the still-unformalized Erdős–Sós equality theorem. -/
theorem external_degree_cap_strict {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (L : Finset V) (s : V) (hs : s ∉ L)
    (parent : W → W) (lam : Nat)
    (hparent : ∀ x, x ∉ A → parent x ∈ A ∧ ∀ y, T.Adj x y → y=parent x)
    (hleaves : ∀ p ∈ A, (Finset.univ.filter
      (fun x => x ∉ A ∧ parent x=p)).card ≤ lam)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hF : (T.induce (A : Set W)).IsTree) (hf : 2 ≤ A.card)
    (hfree : ¬ Contains G T)
    (hbase : cutDegree G L s ≤ L.card-1) :
    cutDegree G L s ≤ min (L.card-1)
      (max (A.card-1+lam)
        ((L.card+1)*(A.card-2)/2+1-edgeCount (G.induce (L : Set V)))-1) := by
  classical
  apply le_min hbase
  by_contra hn
  let M := max (A.card-1+lam)
    ((L.card+1)*(A.card-2)/2+1-edgeCount (G.induce (L : Set V)))
  change ¬ cutDegree G L s ≤ M-1 at hn
  have hM : M ≤ cutDegree G L s := by omega
  have hgood : A.card-1+lam ≤ cutDegree G L s :=
    (le_max_left _ _).trans hM
  have hd0 : (L.card+1)*(A.card-2)/2+1-edgeCount (G.induce (L : Set V))
      ≤ cutDegree G L s := (le_max_right _ _).trans hM
  have hd : (A.card-2)*(L.card+1) <
      2*(edgeCount (G.induce (L : Set V))+cutDegree G L s) := by
    rw [Nat.mul_comm (A.card-2) (L.card+1)]
    omega
  have hc := external_vertex_core_of_strict_density G (T.induce (A : Set W))
    hF L s hs (by simpa using hf) (by simpa using hd)
  exact hfree (contains_of_external_core G T A L s hs parent lam
    hparent hleaves hdeg hgood hc)

#print axioms contains_of_external_core
#print axioms external_degree_cap_strict
end Erdos580
