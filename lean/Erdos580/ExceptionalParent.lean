import Erdos580.MarkedLeaves
import Erdos580.RefinedPeeling

namespace Erdos580

/-- An embedding on C with the designated vertices P in the high part X
and the remaining vertices in Y. The domain need not be the whole tree. -/
def PartEmbedding {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (T : SimpleGraph W) (C P : Finset W)
    (X Y : Finset V) (f : W → V) : Prop :=
  Set.InjOn f (C : Set W) ∧
  (∀ u ∈ C, ∀ v ∈ C, T.Adj u v → G.Adj (f u) (f v)) ∧
  (∀ u ∈ C, u ∈ P → f u ∈ X) ∧
  (∀ u ∈ C, u ∉ P → f u ∈ Y)

/-- Restore the exceptional parent's leaves first if its image is low;
if its image is high, all original leaves can be restored directly. -/
theorem exceptional_restore {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (X Y : Finset V) (hdis : Disjoint X Y)
    (C P J : Finset W) (w : W) (hw : w ∈ C)
    (f : W → V) (hI : Set.InjOn f (C : Set W))
    (hE : ∀ u ∈ C, ∀ v ∈ C, T.Adj u v → G.Adj (f u) (f v))
    (hP : P ⊆ C)
    (hJ : ∀ x ∈ J, x ∉ C ∧ ∀ y, T.Adj x y → y=w)
    (hrest : ∀ x, x ∉ C → x ∉ J → ∃ p ∈ P, ∀ y, T.Adj x y → y=p)
    (hdeg : ∀ x ∈ X, Fintype.card W ≤ (neighbors G x).card)
    (hhigh : ∀ x ∈ P, f x ∈ X)
    (hother : ∀ x ∈ C, x ∉ P → x ≠ w → f x ∈ Y)
    (hgood : f w ∈ X ∨ (f w ∈ Y ∧ (P ∪ J).card ≤ cutDegree G X (f w))) :
    Contains G T := by
  classical
  rcases hgood with hx | ⟨hy,hd⟩
  · apply restore_leaves G T C f
    refine ⟨hI,hE,?_⟩
    intro x hxc
    by_cases hj : x ∈ J
    · exact ⟨w,hw,(hJ x hj).2,hdeg _ hx⟩
    · obtain ⟨p,hp,hunique⟩ := hrest x hxc hj
      exact ⟨p,hP hp,hunique,hdeg _ (hhigh p hp)⟩
  · apply contains_of_marked_leaf_block G T C (C ∪ J) (P ∪ J) X f
      Finset.subset_union_left hI hE
    · intro u hu hux
      by_cases hp : u ∈ P
      · exact Finset.mem_union_left J hp
      · exfalso
        by_cases he : u=w
        · subst u
          exact Finset.disjoint_left.mp hdis hux hy
        · exact Finset.disjoint_left.mp hdis hux (hother u hu hp he)
    · intro x hx hxc
      rcases Finset.mem_union.mp hx with hc | hj
      · exact False.elim (hxc hc)
      · exact Finset.mem_union_right P hj
    · intro x hx hxc
      rcases Finset.mem_union.mp hx with hc | hj
      · exact False.elim (hxc hc)
      · exact ⟨w,hw,(hJ x hj).2,hd⟩
    · intro x hx
      have hxc : x ∉ C := fun h => hx (Finset.mem_union_left J h)
      have hxj : x ∉ J := fun h => hx (Finset.mem_union_right C h)
      obtain ⟨p,hp,hunique⟩ := hrest x hxc hxj
      exact ⟨p,hP hp,hunique,hdeg _ (hhigh p hp)⟩

/-- Insert the missing core leaf at any unused adjacent image.
This elementary operation permits the exceptional parent to move
from the low side to the high side. -/
theorem exceptional_insert_core {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (T : SimpleGraph W) (C : Finset W)
    (w p : W) (hw : w ∈ C) (hp : p ∈ C.erase w)
    (hunique : ∀ y ∈ C, T.Adj w y → y=p)
    (f : W → V) (hI : Set.InjOn f (C.erase w : Set W))
    (hE : ∀ u ∈ C.erase w, ∀ v ∈ C.erase w, T.Adj u v → G.Adj (f u) (f v))
    (z : V) (hz : G.Adj (f p) z)
    (hfresh : ∀ u ∈ C.erase w, z ≠ f u) :
    ∃ g : W → V, Set.InjOn g (C : Set W) ∧
      (∀ u ∈ C, ∀ v ∈ C, T.Adj u v → G.Adj (g u) (g v)) ∧
      g w=z ∧ (∀ u ∈ C.erase w, g u=f u) := by
  classical
  let g := Function.update f w z
  have gw : g w=z := by simp [g]
  have gc : ∀ u ∈ C.erase w, g u=f u := by
    intro u hu
    simp [g,Function.update_of_ne (Finset.mem_erase.mp hu).1]
  have hmem : ∀ u ∈ C, u≠w → u ∈ C.erase w :=
    fun u hu hn => Finset.mem_erase.mpr ⟨hn,hu⟩
  refine ⟨g,?_,?_,gw,gc⟩
  · intro u hu v hv huv
    change u ∈ C at hu
    change v ∈ C at hv
    by_cases huw : u=w <;> by_cases hvw : v=w
    · exact huw.trans hvw.symm
    · subst u
      exact False.elim (hfresh v (hmem v hv hvw)
        (by simpa only [gw,gc v (hmem v hv hvw)] using huv))
    · subst v
      exact False.elim (hfresh u (hmem u hu huw)
        (by simpa only [gw,gc u (hmem u hu huw)] using huv.symm))
    · exact hI (hmem u hu huw) (hmem v hv hvw)
        (by simpa only [gc u (hmem u hu huw),gc v (hmem v hv hvw)] using huv)
  · intro u hu v hv huv
    by_cases huw : u=w <;> by_cases hvw : v=w
    · exact False.elim (huv.ne (huw.trans hvw.symm))
    · subst u
      have he := hunique v hv huv
      subst v
      rw [gw,gc p hp]
      exact G.symm hz
    · subst v
      have he := hunique u hu (T.symm huv)
      subst u
      rw [gc p hp,gw]
      exact hz
    · rw [gc u (hmem u hu huw),gc v (hmem v hv hvw)]
      exact hE u (hmem u hu huw) v (hmem v hv hvw) huv

/-- The actual structural implication in Lemma 3.3, separated from
the finite rooted-order witnesses. The two embedding hypotheses are
provided by rooted bicore embeddings for C and C-w, respectively.
All edges counted in the conclusion belong to the original host. -/
theorem exceptional_bound_of_rooted_embeddings
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (T : SimpleGraph W)
    (X Y : Finset V) (k a b D : Nat)
    (hX : X.card=k) (hY : Y.card=k) (hdis : Disjoint X Y)
    (hcover : X ∪ Y = Finset.univ)
    (hk : Fintype.card W ≤ k) (ha : 1 ≤ a) (hak : a ≤ k) (hb : 1 ≤ b) (hbk : b ≤ k)
    (hdeg : ∀ x ∈ X, k ≤ (neighbors G x).card)
    (C P J : Finset W) (w p : W) (hw : w ∈ C)
    (hp : p ∈ P) (hP : P ⊆ C.erase w) (hsize : P.card ≤ a)
    (hM : (P ∪ J).card ≤ D+1)
    (hunique : ∀ y ∈ C, T.Adj w y → y=p)
    (hJ : ∀ x ∈ J, x ∉ C ∧ ∀ y, T.Adj x y → y=w)
    (hrest : ∀ x, x ∉ C → x ∉ J → ∃ p' ∈ P, ∀ y, T.Adj x y → y=p')
    (hfull : ∀ A B : Finset V, A ⊆ X → B ⊆ Y →
      a ≤ A.card → b ≤ B.card →
      (∀ x ∈ A, b ≤ cutDegree G B x) →
      (∀ y ∈ B, a ≤ cutDegree G A y) →
      ∀ y ∈ B, ∃ f : W → V, PartEmbedding G T C P A B f ∧ f w=y)
    (hpartial : ∀ A B : Finset V, A ⊆ X → B ⊆ Y →
      a ≤ A.card → b ≤ B.card →
      (∀ x ∈ A, b ≤ cutDegree G B x) →
      (∀ y ∈ B, a ≤ cutDegree G A y) →
      ∀ x ∈ A, ∃ f : W → V, PartEmbedding G T (C.erase w) P A B f ∧ f p=x)
    (hfree : ¬ Contains G T) :
    cutEdges G X Y ≤ max (k*(a+b-2)-(a-1)*(b-1))
      (max (k*D) ((k-a+1)*D+(a-1)*(k-a))) := by
  classical
  have hPC : P ⊆ C := hP.trans (Finset.erase_subset _ _)
  have hpC := hP hp
  have hwP : w ∉ P := fun h => (Finset.mem_erase.mp (hP h)).1 rfl
  have hd : ∀ x ∈ X, Fintype.card W ≤ (neighbors G x).card :=
    fun x hx => hk.trans (hdeg x hx)
  by_cases hc : HasBicore G X Y (a-1) (b-1)
  · obtain ⟨A,B,hA,hB,haA,hbB,hl,hr⟩ := hc
    have haA' : a ≤ A.card := by omega
    have hbB' : b ≤ B.card := by omega
    have hl' : ∀ x ∈ A, b ≤ cutDegree G B x := fun x hx => by have h := hl x hx; omega
    have hr' : ∀ y ∈ B, a ≤ cutDegree G A y := fun y hy => by have h := hr y hy; omega
    have hBbad : ∀ y ∈ B, cutDegree G X y ≤ D := by
      intro y hy
      by_contra hn
      obtain ⟨f,⟨hfi,hfe,hfh,hfl⟩,hwf⟩ := hfull A B hA hB haA' hbB' hl' hr' y hy
      apply hfree (exceptional_restore G T X Y hdis C P J w hw f hfi hfe hPC hJ hrest hd
        (fun u hu => hA (hfh u (hPC hu) hu))
        (fun u hu hn _ => hB (hfl u hu hn)) ?_)
      right
      rw [hwf]
      exact ⟨hB hy,hM.trans (by omega)⟩
    have hinsert : ∀ x ∈ A, ∀ z, G.Adj x z →
        (z ∈ X ∨ (z ∈ Y ∧ D < cutDegree G X z)) →
        (z ∈ X → a ≤ cutDegree G X x) → Contains G T := by
      intro x hx z hz hgood hbudget
      obtain ⟨f,⟨hfi,hfe,hfh,hfl⟩,hfp⟩ := hpartial A B hA hB haA' hbB' hl' hr' x hx
      have hfinish : ∀ v, G.Adj x v →
          (∀ u ∈ C.erase w, v ≠ f u) →
          (v ∈ X ∨ (v ∈ Y ∧ D < cutDegree G X v)) → Contains G T := by
        intro v hv hfresh hvGood
        obtain ⟨g,hgi,hge,hgw,hkeep⟩ :=
          exceptional_insert_core G T C w p hw hpC hunique f hfi hfe v
            (by rw [hfp]; exact hv) hfresh
        apply exceptional_restore G T X Y hdis C P J w hw g hgi hge hPC hJ hrest hd
        · intro u hu
          rw [hkeep u (hP hu)]
          exact hA (hfh u (hP hu) hu)
        · intro u hu hn hne
          have huc := Finset.mem_erase.mpr ⟨hne,hu⟩
          rw [hkeep u huc]
          exact hB (hfl u huc hn)
        · rw [hgw]
          rcases hvGood with h | ⟨h,hd'⟩
          · exact Or.inl h
          · exact Or.inr ⟨h,hM.trans (by omega)⟩
      rcases hgood with hzX | ⟨hzY,hzGood⟩
      · have hbudget' := hbudget hzX
        let U := (P.erase p).image f
        have hU : U.card < a := by
          have h := Finset.card_erase_of_mem hp
          have h' : U.card ≤ (P.erase p).card := Finset.card_image_le
          omega
        obtain ⟨v,hv,hvU⟩ := free_neighbor (neighbors G x ∩ X) U
          (lt_of_lt_of_le hU hbudget')
        have hvX := (Finset.mem_inter.mp hv).2
        have hva := (mem_neighbors_iff G x v).mp (Finset.mem_inter.mp hv).1
        apply hfinish v hva _ (Or.inl hvX)
        intro u hu he
        by_cases hup : u ∈ P
        · by_cases hup' : u=p
          · subst u
            rw [hfp] at he
            exact hva.ne he.symm
          · exact hvU (Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨hup',hup⟩,he.symm⟩)
        · have hvY : v ∈ Y := he.symm ▸ hB (hfl u hu hup)
          exact Finset.disjoint_left.mp hdis hvX hvY
      · apply hfinish z hz _ (Or.inr ⟨hzY,hzGood⟩)
        intro u hu he
        by_cases hup : u ∈ P
        · have hzX : z ∈ X := he.symm ▸ hA (hfh u hu hup)
          exact Finset.disjoint_left.mp hdis hzX hzY
        · have hzB : z ∈ B := he.symm ▸ hfl u hu hup
          have hh := hBbad z hzB
          omega
    have hXsmall : ∀ x ∈ A, cutDegree G X x ≤ a-1 := by
      intro x hx
      by_contra hn
      have hpos : 0 < (neighbors G x ∩ X).card := by
        change 0 < cutDegree G X x
        omega
      obtain ⟨z,hz⟩ := Finset.card_pos.mp hpos
      exact hfree (hinsert x hx z ((mem_neighbors_iff G x z).mp (Finset.mem_inter.mp hz).1)
        (Or.inl (Finset.mem_inter.mp hz).2) (fun _ => by omega))
    have hneigh : ∀ x ∈ A, k-a+1 ≤ cutDegree G Y x := by
      intro x hx
      have hcomp : Y=Xᶜ := by
        ext y
        simp only [Finset.mem_compl]
        constructor
        · exact fun hy hx' => Finset.disjoint_left.mp hdis hx' hy
        · intro hy
          have hm : y ∈ X ∪ Y := by rw [hcover]; simp
          exact (Finset.mem_union.mp hm).resolve_left hy
      have hs := degree_split G X x
      rw [← hcomp] at hs
      have h1 := hXsmall x hx
      have h2 := hdeg x (hA hx)
      omega
    have hforbid : ∀ x ∈ A, ∀ y ∈ Y, D < cutDegree G X y → ¬ G.Adj x y := by
      intro x hx y hy hgood hxy
      exact hfree (hinsert x hx y hxy (Or.inr ⟨hy,hgood⟩)
        (fun hyX => False.elim (Finset.disjoint_left.mp hdis hyX hy)))
    exact (exceptional_parent_count G X Y A k a D hX hY ha hak hA haA' hneigh hforbid).trans
      (le_max_right _ _)
  · have h := balanced_peeling G X Y (a-1) (b-1) k hX hY (by omega) (by omega) hc
    apply le_trans _ (le_max_left _ _)
    have he : a-1+(b-1)=a+b-2 := by omega
    rw [he] at h
    omega

#print axioms exceptional_restore
#print axioms exceptional_insert_core
#print axioms exceptional_bound_of_rooted_embeddings
end Erdos580
