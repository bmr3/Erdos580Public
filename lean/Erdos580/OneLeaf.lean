import Erdos580.RootedEmbedding
import Erdos580.RefinedPeeling

namespace Erdos580

/-- The tree after deleting one leaf is presented in a certified rooted
ordering. A surviving bicore forces the original degree of every possible
parent image to be at most the number of occupied first-side positions. -/
theorem one_leaf_survivor_cap {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {t : Nat}
    (G : SimpleGraph V) (T : SimpleGraph W)
    (X Y : Finset V) (p q : Nat) (hdis : Disjoint X Y)
    (C : Finset W) (w parent : W)
    (hC : ∀ u, u ∈ C ↔ u ≠ w) (hp : parent ∈ C)
    (hparent : ∀ v, T.Adj w v → v=parent)
    (e : Fin t ≃ ↥C) (Q : SimpleGraph (Fin t)) (c : Fin t → Bool)
    (hQ : ∀ i j, T.Adj (e i).val (e j).val → Q.Adj i j)
    (horder : OrderedTree Q c)
    (hroot0 : (e.symm ⟨parent,hp⟩).val = 0)
    (hrootSide : c (e.symm ⟨parent,hp⟩) = true)
    (hca : (colorClass c false).card ≤ p+1)
    (hcb : (colorClass c true).card ≤ q+1)
    (hfree : ¬ Contains G T) :
    ∀ A B : Finset V, A ⊆ X → B ⊆ Y →
      p+1 ≤ A.card → q+1 ≤ B.card →
      (∀ x ∈ A, q+1 ≤ cutDegree G B x) →
      (∀ y ∈ B, p+1 ≤ cutDegree G A y) →
      ∀ y ∈ B, cutDegree G X y ≤ p+1 := by
  classical
  intro A B hA hB ha hb hl hr y hy
  by_contra hn
  let part : Bool → Finset V := fun b => if b then B else A
  have hd : Disjoint A B := hdis.mono hA hB
  have hd' : ∀ b d, b ≠ d → Disjoint (part b) (part d) := by
    intro b d h
    cases b <;> cases d <;> simp_all [part,hd,hd.symm]
  have hs : ∀ b, (colorClass c b).card ≤ (part b).card := by
    intro b
    cases b
    · simpa only [part,Bool.false_eq_true,if_false] using hca.trans ha
    · simpa only [part,if_true] using hcb.trans hb
  have hdeg : ∀ b v, v ∈ part b →
      (colorClass c (!b)).card ≤ cutDegree G (part (!b)) v := by
    intro b v hv
    cases b
    · exact hcb.trans (hl v (by simpa [part] using hv))
    · exact hca.trans (hr v (by simpa [part] using hv))
  have hroot : ∀ i : Fin t, i.val=0 → y ∈ part (c i) := by
    intro i hi
    have he : i = e.symm ⟨parent,hp⟩ := Fin.ext (hi.trans hroot0.symm)
    rw [he,hrootSide]
    simpa [part] using hy
  obtain ⟨g,hgi,hga,hpart,hfixed⟩ :=
    rooted_oriented_order_embedding G Q c part horder hd' hs hdeg y hroot
  let U := (colorClass c false).image g
  have hU : U.card ≤ p+1 :=
    (show U.card ≤ (colorClass c false).card from Finset.card_image_le).trans hca
  have hsmall : U.card < (neighbors G y ∩ X).card := by
    change ¬ cutDegree G X y ≤ p+1 at hn
    change U.card < cutDegree G X y
    omega
  obtain ⟨z,hz,hzfree⟩ := free_neighbor (neighbors G y ∩ X) U hsmall
  have hzX := (Finset.mem_inter.mp hz).2
  have hzy := (mem_neighbors_iff G y z).mp (Finset.mem_inter.mp hz).1
  have hzg : ∀ i, z ≠ g i := by
    intro i he
    have hi := hpart i
    by_cases hc : c i = false
    · exact hzfree (Finset.mem_image.mpr
        ⟨i,by simp [colorClass,hc],he.symm⟩)
    · have ht : c i = true := by cases h : c i <;> simp_all
      rw [ht] at hi
      have hgB : g i ∈ B := by simpa [part] using hi
      have hzY : z ∈ Y := by rw [he]; exact hB hgB
      exact Finset.disjoint_left.mp hdis hzX hzY
  let f : W → V := fun u => if hu : u ∈ C then g (e.symm ⟨u,hu⟩) else z
  have hfC : ∀ u (hu : u ∈ C), f u = g (e.symm ⟨u,hu⟩) := by
    intro u hu
    simp [f,hu]
  have hfN : ∀ u, u ∉ C → f u = z := by
    intro u hu
    simp [f,hu]
  have hpmap : f parent = y := (hfC parent hp).trans (hfixed _ hroot0)
  have hnot : ∀ u, u ∉ C → u=w := by
    intro u hu
    by_contra he
    exact hu ((hC u).mpr he)
  apply hfree
  refine ⟨f,?_,?_⟩
  · intro u v huv
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · rw [hfC u hu,hfC v hv] at huv
      exact congrArg Subtype.val (e.symm.injective (hgi huv))
    · rw [hfC u hu,hfN v hv] at huv
      exact False.elim (hzg _ huv.symm)
    · rw [hfN u hu,hfC v hv] at huv
      exact False.elim (hzg _ huv)
    · exact (hnot u hu).trans (hnot v hv).symm
  · intro u v huv
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · rw [hfC u hu,hfC v hv]
      apply hga
      apply hQ
      simpa only [Equiv.apply_symm_apply] using huv
    · have he : v=w := hnot v hv
      subst v
      have hpar := hparent u (T.symm huv)
      subst u
      rw [hpmap,hfN w hv]
      exact hzy
    · have he : u=w := hnot u hu
      subst u
      have hpar := hparent v huv
      subst v
      rw [hfN w hu,hpmap]
      exact G.symm hzy
    · exact False.elim (huv.ne ((hnot u hu).trans (hnot v hv).symm))

/-- Lemma 3.2 for a reduced tree supplied with a checked rooted ordering.
No edge-count or bicore-absence assumptions remain. The ordering and color
class size hypotheses are to be discharged by the tree classification. -/
theorem one_leaf_bound_of_rooted_order {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {t : Nat}
    (G : SimpleGraph V) (T : SimpleGraph W)
    (X Y : Finset V) (k p q : Nat) (hX : X.card=k) (hY : Y.card=k)
    (hp : p+2 ≤ k) (hq : q+1 ≤ k) (hdis : Disjoint X Y)
    (C : Finset W) (w parent : W)
    (hC : ∀ u, u ∈ C ↔ u ≠ w) (hpar : parent ∈ C)
    (hparent : ∀ v, T.Adj w v → v=parent)
    (e : Fin t ≃ ↥C) (Q : SimpleGraph (Fin t)) (c : Fin t → Bool)
    (hQ : ∀ i j, T.Adj (e i).val (e j).val → Q.Adj i j)
    (horder : OrderedTree Q c)
    (hroot0 : (e.symm ⟨parent,hpar⟩).val=0)
    (hrootSide : c (e.symm ⟨parent,hpar⟩)=true)
    (hca : (colorClass c false).card ≤ p+1)
    (hcb : (colorClass c true).card ≤ q+1)
    (hfree : ¬ Contains G T) :
    cutEdges G X Y ≤ min (k*((p+1)+q)-(p+1)*q)
      (max (k*(p+q)-p*q) ((p+1)*k+(k-p-2)*q)) := by
  have hcap := one_leaf_survivor_cap G T X Y p q hdis C w parent
    hC hpar hparent e Q c hQ horder hroot0 hrootSide hca hcb hfree
  have hfull : ¬ HasBicore G X Y (p+1) q := by
    rintro ⟨A,B,hA,hB,ha,hb,hl,hr⟩
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have h1 := hcap A B hA hB (by omega) hb hl
      (fun v hv => by have h := hr v hv; omega) y hy
    have h2 := hr y hy
    have h3 := cutDegree_mono_set G y hA
    omega
  exact one_leaf_count_from_core_cap G X Y k p q hX hY hp hq hfull hcap

#print axioms one_leaf_survivor_cap
#print axioms one_leaf_bound_of_rooted_order
end Erdos580
