import Erdos580.Screening
import Erdos580.GoodCoreRelative
import Erdos580.ExactDensity
import Erdos580.TreeCover

namespace Erdos580

/-- A failed finite feasibility test excludes an actual normalized
counterexample whenever the reduced tree is supplied with the certified
ordering and relative-leaf data of the paper. Both degree tests are
instances of this theorem. -/
theorem contains_of_failed_relative_screen
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {t : Nat}
    (G : SimpleGraph V) (T : SimpleGraph W)
    (X Y : Finset V) (hdis : Disjoint X Y)
    (k m U a b D : Nat) (hX : X.card = k) (hY : Y.card = k)
    (ha : a ≤ k) (hE : 2*m + cutEdges G X Y = k*k)
    (hcap : ∀ y ∈ Y, cutDegree G X y ≤ U)
    (A B M : Finset W) (hAB : A ⊆ B)
    (e : Fin t ≃ ↥A) (Q : SimpleGraph (Fin t)) (c : Fin t → Bool)
    (hQ : ∀ i j, T.Adj (e i).val (e j).val → Q.Adj i j)
    (horder : OrderedTree Q c)
    (hca : (colorClass c false).card ≤ a+1)
    (hcb : (colorClass c true).card ≤ b+1)
    (hM : M.card ≤ D+1)
    (hmark : ∀ u (hu : u ∈ A), c (e.symm ⟨u,hu⟩)=false → u ∈ M)
    (hnew : ∀ x ∈ B, x ∉ A → x ∈ M)
    (hfirst : ∀ x ∈ B, x ∉ A → ∃ (p : W) (hp : p ∈ A),
      (∀ y ∈ B, T.Adj x y → y=p) ∧ c (e.symm ⟨p,hp⟩)=true)
    (hrest : ∀ x, x ∉ B → ∃ p ∈ B,
      (∀ y, T.Adj x y → y=p) ∧
      (∀ hpA : p ∈ A, c (e.symm ⟨p,hpA⟩)=false))
    (hdeg : ∀ v ∈ X, Fintype.card W ≤ (neighbors G v).card)
    (hbad : ¬ Screening.Feasible k (k*k-2*m) U a b D) :
    Contains G T := by
  classical
  by_contra hn
  have hno := good_bicore_absent_of_relative_core G T X Y hdis
    A B M hAB e Q c hQ horder a b D hca hcb hM hmark hnew hfirst hrest hdeg hn
  have hf := Screening.feasible_of_graph G X Y k a b D U hX hY ha hcap hno
  have he : cutEdges G X Y = k*k-2*m := by omega
  rw [he] at hf
  exact hbad hf

/-- A finite representative proof establishes all normalized even orders.
This is an assembly theorem, not a claim that the representative cases
have already been solved. Every smaller target order is included. -/
theorem normalized27_of_representatives
    (reps : (n : Nat) → List (SimpleGraph (Fin n)))
    (hcover : ∀ t, 0<t → t≤13 → TreeCover reps t)
    (hcases : ∀ k, 1≤k → k≤13 → ∀ G : SimpleGraph (Fin (2*k)),
      (high G k).card=k →
      (∀ x ∈ high G k, (neighbors G x).card=k) →
      (∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y) →
      ∀ t, 1≤t → t≤k → ∀ Q ∈ reps t, Contains G Q) :
    NormalizedEvenOrders27 := by
  intro k hk h13 G hcard hdeg hind t ht htk T hT
  obtain ⟨Q,hQ,⟨e⟩⟩ := hcover t (by omega) (by omega) T hT
  exact contains_of_target_iso G T Q e
    (hcases k hk h13 G hcard hdeg hind t ht htk Q hQ)

#print axioms contains_of_failed_relative_screen
#print axioms normalized27_of_representatives
end Erdos580
