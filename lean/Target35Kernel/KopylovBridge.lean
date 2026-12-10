import Target35Kernel.KopylovSaturation
import Target35Kernel.KopylovCoreUpper
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Erdos580.Target35Kernel
open Erdos580 Screening
open scoped BigOperators

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standard vertex two-connectivity: at least three vertices, connected,
and connected after deleting any single vertex. Preconnectedness is
sufficient on these induced graphs, since the remaining set is nonempty. -/
def VertexTwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Preconnected ∧
    ∀ x : V, (G.induce ({v : V | v ≠ x} : Set V)).Preconnected

theorem vertexTwoConnected_mono {G H : SimpleGraph V} (hle : G ≤ H)
    (hc : VertexTwoConnected G) : VertexTwoConnected H := by
  refine ⟨hc.1, hc.2.1.mono hle, ?_⟩
  intro x
  apply SimpleGraph.Preconnected.mono _ (hc.2.2 x)
  intro a b hab
  exact hle hab

theorem cutDegree_mono_graph {G H : SimpleGraph V} (hle : G ≤ H)
    (A : Finset V) (x : V) : cutDegree G A x ≤ cutDegree H A x := by
  unfold cutDegree
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_inter.mpr
    ⟨(mem_neighbors_iff H x y).mpr (hle ((mem_neighbors_iff G x y).mp hn)),ha⟩

/-- A two-connected graph cannot have a vertex with at most one neighbor:
delete that neighbor and use connectivity of the remaining vertices. -/
theorem twoConnected_min_degree (G : SimpleGraph V) (hc : VertexTwoConnected G) :
    ∀ x : V, 2 ≤ cutDegree G Finset.univ x := by
  classical
  intro x
  by_contra hn
  have hdeg : (neighbors G x).card ≤ 1 := by
    unfold cutDegree at hn
    rw [Finset.inter_univ] at hn
    omega
  have hcard := hc.1
  have outside (a b : V) : ∃ w : V, w ≠ a ∧ w ≠ b := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset V) ⊆ {a,b} := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases ha : w = a
      · exact Or.inl ha
      · exact Or.inr (h w ha)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    have hp : ({a,b} : Finset V).card ≤ 2 := by
      by_cases he : a = b <;> simp [he]
    omega
  obtain ⟨y,hy,hN⟩ : ∃ y : V, y ≠ x ∧ neighbors G x ⊆ {y} := by
    by_cases he : (neighbors G x).Nonempty
    · obtain ⟨y,hy⟩ := he
      refine ⟨y,((mem_neighbors_iff G x y).mp hy).ne.symm,?_⟩
      intro w hw
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hdeg w hw y hy)
    · obtain ⟨y,hy,_⟩ := outside x x
      refine ⟨y,hy,?_⟩
      intro w hw
      exact (he ⟨w,hw⟩).elim
  obtain ⟨w,hwx,hwy⟩ := outside x y
  let S : Set V := {v | v ≠ y}
  let a : S := ⟨x,hy.symm⟩
  let b : S := ⟨w,hwy⟩
  letI : Nontrivial S := ⟨⟨a,b,fun he => hwx (congrArg Subtype.val he).symm⟩⟩
  have hp : (G.induce S).Preconnected := hc.2.2 y
  obtain ⟨v,hv⟩ := hp.exists_adj_of_nontrivial a
  change G.Adj x v.val at hv
  have hmem := hN ((mem_neighbors_iff G x v.val).mpr hv)
  exact v.property (Finset.mem_singleton.mp hmem)

theorem edgeCount_induce_all (G : SimpleGraph V) :
    edgeCount (G.induce (↑(Finset.univ : Finset V) : Set V)) = edgeCount G := by
  classical
  have ha := internal_degree_sum G (Finset.univ : Finset V)
  have hb := G.sum_degrees_eq_twice_card_edges
  simp only [cutDegree, Finset.inter_univ, neighbors_eq_neighborFinset,
    SimpleGraph.card_neighborFinset_eq_degree] at ha
  have hc : (∑ x : V, G.degree x) = 2 * edgeCount G := by
    simpa [edgeCount] using hb
  omega

theorem edgeCount_mono_graph {G H : SimpleGraph V} (hle : G ≤ H) :
    edgeCount G ≤ edgeCount H := by
  by_cases he : G = H
  · simp [he]
  · exact Nat.le_of_lt (edgeCount_strict (lt_of_le_of_ne hle he))

/-- The equal-order path case needs no connectivity hypothesis.
The difficult part of Kopylov concerns paths strictly longer than h. -/
theorem endpoint_degree_exact_threshold (G : SimpleGraph V) (h : Nat)
    (hh : 0 < h) (hf : CircumferenceLE G (h-1))
    (z : Fin h → V) (hz : PathSequence G z) :
    cutDegree G (Finset.univ.image z) (z ⟨0,hh⟩) +
    cutDegree G (Finset.univ.image z) (z ⟨h-1,by omega⟩) < h := by
  have hno : ¬ ∃ q : Fin h → V, CycleSequence G hh q := hf h hh (by omega)
  have hb := path_internal_endpoint_sum G hh z hz hno
  change cutDegree G (Finset.univ.image z) (z ⟨0,hh⟩) +
    cutDegree G (Finset.univ.image z) (z ⟨h-1,by omega⟩) ≤ h-1 at hb
  exact lt_of_le_of_lt hb (by omega)

/-- The only remaining path-theoretic premise in this reduction.
It is a proposition, not an axiom or a theorem claimed here. -/
def StrictLongPathEndpointLemma (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) (h : Nat), 5 ≤ h → VertexTwoConnected G →
    CircumferenceLE G (h-1) →
    ∀ (t : Nat) (ht : 0<t) (z : Fin t → V), h < t → PathSequence G z →
      cutDegree G (Finset.univ.image z) (z ⟨0,ht⟩) +
      cutDegree G (Finset.univ.image z) (z ⟨t-1,by omega⟩) < h

theorem endpoint_bound_of_strict (G : SimpleGraph V) (h : Nat)
    (hh : 5 ≤ h) (hc : VertexTwoConnected G) (hf : CircumferenceLE G (h-1))
    (hstrict : StrictLongPathEndpointLemma V) : EndpointDegreeBound G h := by
  intro t ht z hle hz
  by_cases he : t = h
  · subst t
    exact endpoint_degree_exact_threshold G h ht hf z hz
  · exact hstrict G h hh hc hf t ht z (by omega) hz

/-- Kopylov's finite edge bound reduced to precisely the strict-long-path
endpoint statement. Saturation, minimum degree, and core alternatives
are derived, not assumed. This remains a conditional theorem. -/
theorem kopylov_bound_of_strict_long_path (G : SimpleGraph V) (h : Nat)
    (hh : 5 ≤ h) (hn : h ≤ Fintype.card V) (hmax : Fintype.card V ≤ 17)
    (hc : VertexTwoConnected G) (hf : CircumferenceLE G (h-1))
    (hstrict : StrictLongPathEndpointLemma V) :
    edgeCount G ≤ blockUpper h (Fintype.card V-1) := by
  obtain ⟨H,hGH,hH,hsat⟩ := exists_long_nonedge_supergraph G h (by omega) hf
  have hcH := vertexTwoConnected_mono hGH hc
  have hend := endpoint_bound_of_strict H h hh hcH hH hstrict
  have hbound := saturated_block_bound H h hh hn hmax hH hsat hend
    (twoConnected_min_degree H hcH)
  rw [edgeCount_induce_all] at hbound
  exact (edgeCount_mono_graph hGH).trans hbound

end

#print axioms vertexTwoConnected_mono
#print axioms cutDegree_mono_graph
#print axioms twoConnected_min_degree
#print axioms edgeCount_induce_all
#print axioms edgeCount_mono_graph
#print axioms endpoint_degree_exact_threshold
#print axioms endpoint_bound_of_strict
#print axioms kopylov_bound_of_strict_long_path
end Erdos580.Target35Kernel
