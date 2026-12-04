import Erdos580.DegreeCap

namespace Erdos580

/-- Explicit interface for the regularity conclusion of Riordan--Scott.
This is a proposition, not an axiom. Applications below require a proof
of it for the actual pair of graphs. -/
def RegularEquality {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) : Prop :=
  2*edgeCount G = (Fintype.card W-2)*Fintype.card V →
    ¬ Contains G T → ∀ x, (neighbors G x).card = Fintype.card W-2

/-- The strict lower endpoint of Lemma 2.3 follows from regularity alone. -/
theorem lower_m_of_regular_equality (k m : Nat) (hk : 2≤k)
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k))
    (hT : T.IsTree) (hfree : ¬ Contains G T)
    (hcount : m + edgeCount G = k*k)
    (hx : ∃ x, k ≤ (neighbors G x).card)
    (hreg : RegularEquality G T) : 2 * k + 1 ≤ m := by
  classical
  have hb := tree_free_edge_bound T hT (by simpa using hk) G
    (by simp only [Fintype.card_fin]; omega) hfree
  rw [← edgeCount_eq_ncard] at hb
  simp only [Fintype.card_fin] at hb
  have hstrict : 2*edgeCount G < (k-2)*(2*k) := by
    by_contra hn
    have he : 2*edgeCount G = (k-2)*(2*k) := by omega
    have hreg' := hreg (by simpa using he) hfree
    obtain ⟨x,hx⟩ := hx
    have hdeg := hreg' x
    simp only [Fintype.card_fin] at hdeg
    omega
  have hsub : k-2+2=k := by omega
  nlinarith only [hstrict,hcount,hsub]

/-- The equality-case degree of the external vertex in H+s is exactly
its cut degree into H. Thus equality is impossible when it has the
leaf-restoration degree budget. -/
theorem external_vertex_core_of_regular_equality
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) (hF : F.IsTree)
    (L : Finset V) (s : V) (hs : s ∉ L)
    (hf : 2≤Fintype.card W)
    (hd : (Fintype.card W-2)*(L.card+1) ≤
      2*(edgeCount (G.induce (L : Set V))+cutDegree G L s))
    (hlarge : Fintype.card W-2 < cutDegree G L s)
    (hreg : RegularEquality (G.induce ((insert s L : Finset V) : Set V)) F) :
    Contains (G.induce ((insert s L : Finset V) : Set V)) F := by
  classical
  let K := insert s L
  have hk : K.card=L.card+1 := Finset.card_insert_of_notMem hs
  have hcard : Fintype.card (K : Set V) = L.card+1 := by simpa using hk
  by_contra hno
  change ¬ Contains (G.induce (K : Set V)) F at hno
  have hb := tree_free_edge_bound F hF hf (G.induce (K : Set V)) (by omega) hno
  rw [← edgeCount_eq_ncard,hcard] at hb
  have he := induced_insert_edge_count G L s hs
  change edgeCount (G.induce (K : Set V)) =
    edgeCount (G.induce (L : Set V))+cutDegree G L s at he
  have heq : 2*edgeCount (G.induce (K : Set V)) =
      (Fintype.card W-2)*Fintype.card (K : Set V) := by rw [hcard]; omega
  let x : (K : Set V) := ⟨s,by simp [K]⟩
  have hdeg := hreg heq hno x
  rw [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree,
    induced_degree_eq_cut] at hdeg
  change cutDegree G K s = Fintype.card W-2 at hdeg
  have hself : cutDegree G K s = cutDegree G L s := by
    unfold cutDegree
    congr 1
    ext y
    simp only [Finset.mem_inter,mem_neighbors_iff,K,Finset.mem_insert]
    constructor
    · rintro ⟨hy,hy'⟩
      rcases hy' with rfl | hyL
      · exact False.elim (hy.ne rfl)
      · exact ⟨hy,hyL⟩
    · rintro ⟨hy,hyL⟩
      exact ⟨hy,Or.inr hyL⟩
  omega

/-- The exact ceiling version of Lemma 4.1. Only the regularity
conclusion is required, not the classification of complete components. -/
theorem external_degree_cap_of_regular_equality {V W : Type} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (L : Finset V) (s : V) (hs : s ∉ L)
    (parent : W → W) (lam : Nat)
    (hparent : ∀ x, x ∉ A → parent x ∈ A ∧ ∀ y, T.Adj x y → y=parent x)
    (hleaves : ∀ p ∈ A, (Finset.univ.filter
      (fun x => x ∉ A ∧ parent x=p)).card ≤ lam)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hF : (T.induce (A : Set W)).IsTree) (hf : 2≤A.card)
    (hfree : ¬ Contains G T)
    (hbase : cutDegree G L s ≤ L.card-1)
    (hreg : RegularEquality (G.induce ((insert s L : Finset V) : Set V))
      (T.induce (A : Set W))) :
    cutDegree G L s ≤ min (L.card-1)
      (max (A.card-1+lam)
        (((L.card+1)*(A.card-2)+1)/2-edgeCount (G.induce (L : Set V)))-1) := by
  classical
  apply le_min hbase
  by_contra hn
  let M := max (A.card-1+lam)
    (((L.card+1)*(A.card-2)+1)/2-edgeCount (G.induce (L : Set V)))
  change ¬ cutDegree G L s ≤ M-1 at hn
  have hM : M ≤ cutDegree G L s := by omega
  have hgood : A.card-1+lam ≤ cutDegree G L s := (le_max_left _ _).trans hM
  have hd0 : ((L.card+1)*(A.card-2)+1)/2-edgeCount (G.induce (L : Set V))
      ≤ cutDegree G L s := (le_max_right _ _).trans hM
  have hd : (A.card-2)*(L.card+1) ≤
      2*(edgeCount (G.induce (L : Set V))+cutDegree G L s) := by
    rw [Nat.mul_comm (A.card-2) (L.card+1)]
    omega
  have hlarge : A.card-2 < cutDegree G L s := by omega
  have hc := external_vertex_core_of_regular_equality G (T.induce (A : Set W))
    hF L s hs (by simpa using hf) (by simpa using hd) (by simpa using hlarge) hreg
  exact hfree (contains_of_external_core G T A L s hs parent lam
    hparent hleaves hdeg hgood hc)

/-- A partition into equal-sized components implies divisibility.
An equivalence is the explicit finite witness of the partition. -/
theorem dvd_of_uniform_components {V : Type} [Fintype V] (f t : Nat)
    (e : V ≃ Fin t × Fin (f-1)) : f-1 ∣ Fintype.card V := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact ⟨t,by rw [h,Nat.mul_comm]⟩

/-- For nondivisible sizes the upper density endpoint is strict,
once the equal-component conclusion has been established. -/
theorem strict_density_of_nondvd (k f m : Nat) (h : 2*m≤k*(f-2))
    (hnd : ¬ f-1 ∣ k)
    (heq : 2*m=k*(f-2) → ∃ t : Nat, k=t*(f-1)) :
    2*m<k*(f-2) := by
  by_contra hn
  obtain ⟨t,ht⟩ := heq (by omega)
  apply hnd
  exact ⟨t,by rw [ht,Nat.mul_comm]⟩

/-- The four residual size pairs listed in the manuscript do not admit
equality in the core density bound. This finite arithmetic fact does
not establish that every tree reduces to one of these pairs. -/
theorem residual_core_nondvd (k f : Nat)
    (h : (k=11 ∧ f=8) ∨ (k=12 ∧ f=9) ∨
      (k=13 ∧ (f=9 ∨ f=10))) : ¬ f-1 ∣ k := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,h⟩
  · decide
  · decide
  · rcases h with rfl | rfl <;> decide

#print axioms lower_m_of_regular_equality
#print axioms external_vertex_core_of_regular_equality
#print axioms external_degree_cap_of_regular_equality
#print axioms dvd_of_uniform_components
#print axioms strict_density_of_nondvd
#print axioms residual_core_nondvd
end Erdos580
