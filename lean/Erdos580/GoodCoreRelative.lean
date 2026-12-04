import Erdos580.RelativeLeaves
import Erdos580.RootedEmbedding
import Erdos580.RefinedPeeling

namespace Erdos580

/-- The second good-degree test allows omitted core leaves with original
leaf children; the first phase is relative to the intermediate tree.
A is the reduced tree, B includes the first block of restored leaves,
and M counts all target positions allowed to use the high host part X.
A certified ordering of the reduced tree supplies the only structural
input. The low images have sufficient original degree into X; the
remaining leaves have parents of full degree. -/
theorem good_bicore_absent_of_relative_core
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {t : Nat}
    (G : SimpleGraph V) (T : SimpleGraph W)
    (X Y : Finset V) (hdis : Disjoint X Y)
    (A B M : Finset W) (hAB : A ⊆ B)
    (e : Fin t ≃ ↥A) (Q : SimpleGraph (Fin t)) (c : Fin t → Bool)
    (hQ : ∀ i j, T.Adj (e i).val (e j).val → Q.Adj i j)
    (horder : OrderedTree Q c)
    (a b D : Nat)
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
    (hfree : ¬ Contains G T) :
    ¬ HasBicore G X (Y.filter (fun y => D < cutDegree G X y)) a b := by
  classical
  rintro ⟨P,R,hP,hR,hpa,hrb,hleft,hright⟩
  let Z := Y.filter (fun y => D < cutDegree G X y)
  have hR' : R ⊆ Y := hR.trans (Finset.filter_subset _ _)
  let part : Bool → Finset V := fun z => if z then R else P
  have hd : Disjoint P R := hdis.mono hP hR'
  have hd' : ∀ x y, x ≠ y → Disjoint (part x) (part y) := by
    intro x y h
    cases x <;> cases y <;> simp_all [part,hd,hd.symm]
  have hs : ∀ z, (colorClass c z).card ≤ (part z).card := by
    intro z
    cases z
    · simpa only [part,Bool.false_eq_true,if_false] using hca.trans hpa
    · simpa only [part,if_true] using hcb.trans hrb
  have hdegree : ∀ z v, v ∈ part z →
      (colorClass c (!z)).card ≤ cutDegree G (part (!z)) v := by
    intro z v hv
    cases z
    · exact hcb.trans (hleft v (by simpa [part] using hv))
    · exact hca.trans (hright v (by simpa [part] using hv))
  obtain ⟨v0,hv0⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  -- For the initial image choose the correct part for whichever color
  -- happens to occur at the first position.
  let v : V := if ∃ i : Fin t, i.val=0 ∧ c i=true
    then Classical.choose (Finset.card_pos.mp (show 0 < R.card by omega))
    else v0
  have hv : ∀ i : Fin t, i.val=0 → v ∈ part (c i) := by
    intro i hi
    by_cases hc : c i=true
    · have hex : ∃ j : Fin t, j.val=0 ∧ c j=true := ⟨i,hi,hc⟩
      rw [hc]
      simpa [v,hex,part] using
        (Classical.choose_spec (Finset.card_pos.mp (show 0 < R.card by omega)))
    · have hfalse : c i=false := by cases he : c i <;> simp_all
      have hn : ¬ ∃ j : Fin t, j.val=0 ∧ c j=true := by
        rintro ⟨j,hj,hjc⟩
        have he : j=i := Fin.ext (hj.trans hi.symm)
        exact hc (he ▸ hjc)
      rw [hfalse]
      simpa [v,hn,part] using hv0
  obtain ⟨g,hgi,hga,hgp,_⟩ :=
    rooted_oriented_order_embedding G Q c part horder hd' hs hdegree v hv
  let f : W → V := fun u => if hu : u ∈ A then g (e.symm ⟨u,hu⟩) else v0
  have hf : ∀ u (hu : u ∈ A), f u=g (e.symm ⟨u,hu⟩) := by
    intro u hu
    simp [f,hu]
  have hfP : ∀ u (hu : u ∈ A), c (e.symm ⟨u,hu⟩)=false → f u ∈ P := by
    intro u hu hc
    have h := hgp (e.symm ⟨u,hu⟩)
    rw [hc] at h
    rw [hf u hu]
    simpa [part] using h
  have hfR : ∀ u (hu : u ∈ A), c (e.symm ⟨u,hu⟩)=true → f u ∈ R := by
    intro u hu hc
    have h := hgp (e.symm ⟨u,hu⟩)
    rw [hc] at h
    rw [hf u hu]
    simpa [part] using h
  apply hfree
  apply contains_of_relative_leaf_block G T A B M X f hAB
  · intro u hu w hw he
    change u ∈ A at hu
    change w ∈ A at hw
    rw [hf u hu,hf w hw] at he
    exact congrArg Subtype.val (e.symm.injective (hgi he))
  · intro u hu w hw huw
    rw [hf u hu,hf w hw]
    apply hga
    apply hQ
    simpa only [Equiv.apply_symm_apply] using huw
  · intro u hu hx
    by_cases hc : c (e.symm ⟨u,hu⟩)=false
    · exact hmark u hu hc
    · have ht : c (e.symm ⟨u,hu⟩)=true := by
        cases he : c (e.symm ⟨u,hu⟩) <;> simp_all
      exact False.elim (Finset.disjoint_left.mp hdis hx (hR' (hfR u hu ht)))
  · exact hnew
  · intro x hxB hxA
    obtain ⟨p,hp,hunique,hc⟩ := hfirst x hxB hxA
    have hpR := hfR p hp hc
    have hpGood := (Finset.mem_filter.mp (hR hpR)).2
    exact ⟨p,hp,hunique,hM.trans (by omega)⟩
  · intro x hx
    obtain ⟨p,hp,hunique,hc⟩ := hrest x hx
    refine ⟨p,hp,hunique,?_⟩
    intro hpA
    exact hP (hfP p hpA (hc hpA))
  · exact hdeg

#print axioms good_bicore_absent_of_relative_core
end Erdos580
