import Erdos580.EqualityLayoutCheck
import Erdos580.TreeWitness

namespace Erdos580.Equality
open GraphConnection

/-- The two conclusions of equality, on the actual covered target.
The second conclusion is required only for a nonstar. -/
theorem equality_of_covered_layout_table {n : Nat} (h2 : 2≤n)
    (xs : Array Edges) (rs : Array (EqualityLayout n))
    (hcover : CoversRows n xs) (hrows : LayoutTableOK (by omega) xs rs)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 0<Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(n-2)*Fintype.card V)
    (hfree : ¬ Contains G T) :
    (∀ v, (neighbors G v).card=n-2) ∧
      ((¬ ∃ p : Fin n, ∀ u v, T.Adj u v → u=p ∨ v=p) →
        ∀ x y z, G.Adj x y → G.Adj y z → x≠z → G.Adj x z) := by
  have hreg := regular_of_covered_layout_table h2 xs rs hcover hrows T hT G hn heq hfree
  refine ⟨hreg,?_⟩
  intro hstar
  obtain ⟨i,⟨e⟩⟩ := hcover T hT
  obtain ⟨r,hr⟩ := layoutTable_lookup (by omega : 0<n) xs rs hrows i
  have hfreeQ : ¬ Contains G (pattern n xs[i.val]) :=
    fun hc => hfree (contains_of_target_iso G T _ e hc)
  cases r with
  | star p =>
    exfalso
    apply hstar
    refine ⟨e.symm p,?_⟩
    intro u v huv
    have h := hr (e u) (e v) (e.toHom.map_adj huv)
    rcases h with h | h
    · exact Or.inl (e.injective (h.trans (e.apply_symm_apply p).symm))
    · exact Or.inr (e.injective (h.trans (e.apply_symm_apply p).symm))
  | branch a s p core row ordered seed =>
    obtain ⟨_,_,h4,_,hseed⟩ := hr
    exact no_inducedP3_of_seedOK (by omega) h4 xs[i.val] ordered seed hseed G
      (fun v => le_of_eq (hreg v).symm) hfreeQ

/-- Relabel the target without altering the equality hypothesis on the
host. This is useful for induced cores whose vertex type is a subtype. -/
theorem equality_transport_from_fin {W V : Type} [Fintype W] [Fintype V]
    [DecidableEq V] (T : SimpleGraph W) (hT : T.IsTree)
    (G : SimpleGraph V) (hfree : ¬ Contains G T)
    (H : ∀ Q : SimpleGraph (Fin (Fintype.card W)), Q.IsTree → ¬ Contains G Q →
      (∀ v, (neighbors G v).card=Fintype.card W-2) ∧
      ((¬ ∃ p, ∀ u v, Q.Adj u v → u=p ∨ v=p) →
        ∀ x y z, G.Adj x y → G.Adj y z → x≠z → G.Adj x z)) :
    (∀ v, (neighbors G v).card=Fintype.card W-2) ∧
      ((¬ ∃ p, ∀ u v, T.Adj u v → u=p ∨ v=p) →
        ∀ x y z, G.Adj x y → G.Adj y z → x≠z → G.Adj x z) := by
  classical
  let e := Fintype.equivFin W
  let Q := T.comap e.symm
  let iso : Q ≃g T := SimpleGraph.Iso.comap e.symm T
  have hQ : Q.IsTree := iso.isTree_iff.mpr hT
  have hno : ¬ Contains G Q := fun hc =>
    hfree (contains_of_target_iso G T Q iso.symm hc)
  obtain ⟨hr,hl⟩ := H Q hQ hno
  refine ⟨hr,?_⟩
  intro hn
  apply hl
  rintro ⟨p,hp⟩
  apply hn
  refine ⟨e.symm p,?_⟩
  intro u v ha
  have h : Q.Adj (e u) (e v) := by
    change T.Adj (e.symm (e u)) (e.symm (e v))
    simpa only [Equiv.symm_apply_apply] using ha
  rcases hp (e u) (e v) h with hu | hv
  · exact Or.inl (e.injective (hu.trans (e.apply_symm_apply p).symm))
  · exact Or.inr (e.injective (hv.trans (e.apply_symm_apply p).symm))

#print axioms equality_of_covered_layout_table
#print axioms equality_transport_from_fin
end Erdos580.Equality
