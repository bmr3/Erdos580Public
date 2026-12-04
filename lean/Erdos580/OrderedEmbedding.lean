import Erdos580.BipartitePeeling

namespace Erdos580

def colorClass {t : Nat} (side : Fin t → Bool) (b : Bool) : Finset (Fin t) :=
  Finset.univ.filter (fun x => side x = b)

def OrderedTree {t : Nat} (T : SimpleGraph (Fin t)) (side : Fin t → Bool) : Prop :=
  (∀ x y, T.Adj x y → side x ≠ side y) ∧
  (∀ x y z : Fin t, y.val < x.val → z.val < x.val →
    T.Adj x y → T.Adj x z → y = z)

private def prefixSet (t i : Nat) : Finset (Fin t) :=
  Finset.univ.filter (fun x => x.val < i)

private theorem mem_prefixSet {t i : Nat} (x : Fin t) :
    x ∈ prefixSet t i ↔ x.val < i := by simp [prefixSet]

/-- A greedy insertion proof for a tree supplied in parent-before-child order.
    Only the size of the corresponding color class is charged to each host part. -/
theorem oriented_order_embedding {V : Type*} [Fintype V] [DecidableEq V]
    {t : Nat} (G : SimpleGraph V) (T : SimpleGraph (Fin t))
    (side : Fin t → Bool) (part : Bool → Finset V)
    (horder : OrderedTree T side)
    (hdis : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (hsize : ∀ b, (colorClass side b).card ≤ (part b).card)
    (hdeg : ∀ b v, v ∈ part b →
      (colorClass side (!b)).card ≤ cutDegree G (part (!b)) v)
    (v0 : V) : Contains G T := by
  classical
  have go : ∀ i : Nat, i ≤ t → ∃ f : Fin t → V,
      Set.InjOn f (prefixSet t i : Set (Fin t)) ∧
      (∀ u ∈ prefixSet t i, f u ∈ part (side u)) ∧
      (∀ u ∈ prefixSet t i, ∀ v ∈ prefixSet t i,
        T.Adj u v → G.Adj (f u) (f v)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨fun _ => v0, ?_, ?_, ?_⟩
      · intro u hu
        have h := (mem_prefixSet u).mp hu
        omega
      · intro u hu
        have h := (mem_prefixSet u).mp hu
        omega
      · intro u hu
        have h := (mem_prefixSet u).mp hu
        omega
    | succ i ih =>
      intro hi
      have hit : i < t := by omega
      obtain ⟨f,hf,hpart,hedge⟩ := ih (by omega)
      let x : Fin t := ⟨i,hit⟩
      let P := prefixSet t i
      have hx : x ∉ P := by
        change x ∉ prefixSet t i
        rw [mem_prefixSet]
        exact Nat.lt_irrefl i
      have hprefix : prefixSet t (i+1) = insert x P := by
        ext w
        simp only [mem_prefixSet, Finset.mem_insert, P]
        constructor
        · intro hw
          by_cases h : w.val = i
          · left
            apply Fin.ext
            exact h
          · right
            omega
        · rintro (rfl | h)
          · change i < i+1
            omega
          · omega
      let C := colorClass side (side x)
      let R := P.filter (fun w => side w = side x)
      let U := R.image f
      have hxC : x ∈ C := by simp [C,colorClass]
      have hR : R ⊆ C.erase x := by
        intro w hw
        have hh := Finset.mem_filter.mp hw
        apply Finset.mem_erase.mpr
        refine ⟨?_,?_⟩
        · intro he
          exact hx (he ▸ hh.1)
        · simpa [C,colorClass] using hh.2
      have hsmall : U.card < C.card := by
        have h1 : U.card ≤ R.card := Finset.card_image_le
        have h2 := Finset.card_le_card hR
        rw [Finset.card_erase_of_mem hxC] at h2
        have h3 : 0 < C.card := Finset.card_pos.mpr ⟨x,hxC⟩
        omega
      have hz : ∃ z ∈ part (side x), z ∉ U ∧
          ∀ y ∈ P, T.Adj x y → G.Adj z (f y) := by
        by_cases hprev : ∃ y ∈ P, T.Adj x y
        · obtain ⟨p,hp,hxp⟩ := hprev
          have hside : Bool.not (side p) = side x := by
            have hne := horder.1 x p hxp
            cases h1 : side x <;> cases h2 : side p <;> simp_all
          have hcap := hdeg (side p) (f p) (hpart p hp)
          rw [hside] at hcap
          change C.card ≤ ((neighbors G (f p)) ∩ part (side x)).card at hcap
          obtain ⟨z,hz,hfree⟩ := free_neighbor
            (neighbors G (f p) ∩ part (side x)) U (lt_of_lt_of_le hsmall hcap)
          have hza := Finset.mem_inter.mp hz
          refine ⟨z,hza.2,hfree,?_⟩
          intro y hy hxy
          have hpv : p.val < x.val := (mem_prefixSet p).mp hp
          have hyv : y.val < x.val := (mem_prefixSet y).mp hy
          have he := horder.2 x p y hpv hyv hxp hxy
          subst y
          exact G.symm ((mem_neighbors_iff G (f p) z).mp hza.1)
        · obtain ⟨z,hz,hfree⟩ := free_neighbor (part (side x)) U
            (lt_of_lt_of_le hsmall (hsize (side x)))
          exact ⟨z,hz,hfree,fun y hy hxy => False.elim (hprev ⟨y,hy,hxy⟩)⟩
      obtain ⟨z,hzp,hzU,hzadj⟩ := hz
      have hzfree : ∀ y ∈ P, z ≠ f y := by
        intro y hy he
        by_cases hsame : side y = side x
        · apply hzU
          exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hsame⟩,he.symm⟩
        · have hh := hpart y hy
          rw [← he] at hh
          exact Finset.disjoint_left.mp (hdis (side y) (side x) hsame) hh hzp
      let g := Function.update f x z
      have gx : g x = z := by simp [g]
      have gP : ∀ y ∈ P, g y = f y := by
        intro y hy
        have hne : y ≠ x := fun he => hx (he ▸ hy)
        simp [g,Function.update_of_ne hne]
      refine ⟨g,?_,?_,?_⟩
      · rw [hprefix]
        intro u hu v hv huv
        change u ∈ insert x P at hu
        change v ∈ insert x P at hv
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · rfl
          · exact False.elim (hzfree v hv (by simpa only [gx,gP v hv] using huv))
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact False.elim (hzfree u hu (by simpa only [gx,gP u hu] using huv.symm))
          · exact hf hu hv (by simpa only [gP u hu,gP v hv] using huv)
      · rw [hprefix]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [gx]
          exact hzp
        · rw [gP u hu]
          exact hpart u hu
      · rw [hprefix]
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact False.elim (huv.ne rfl)
          · rw [gx,gP v hv]
            exact hzadj v hv huv
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · rw [gP u hu,gx]
            exact G.symm (hzadj u hu (T.symm huv))
          · rw [gP u hu,gP v hv]
            exact hedge u hu v hv huv
  obtain ⟨f,hf,_,he⟩ := go t le_rfl
  have hall : ∀ x : Fin t, x ∈ prefixSet t t :=
    fun x => (mem_prefixSet x).mpr x.isLt
  refine ⟨f,?_,?_⟩
  · intro u v h
    exact hf (hall u) (hall v) h
  · intro u v huv
    exact he u (hall u) v (hall v) huv

/-- Connect the rectangular peeling bound to actual ordered tree embeddings. -/
theorem oriented_embedding_of_dense {V : Type*} [Fintype V] [DecidableEq V]
    {t : Nat} (G : SimpleGraph V) (T : SimpleGraph (Fin t))
    (side : Fin t → Bool) (X Y : Finset V) (a b : Nat)
    (horder : OrderedTree T side)
    (hX : a ≤ X.card) (hY : b ≤ Y.card) (hdis : Disjoint X Y)
    (ha : (colorClass side false).card ≤ a+1)
    (hb : (colorClass side true).card ≤ b+1)
    (hdense : b*X.card+a*Y.card < cutEdges G X Y+a*b) :
    Contains G T := by
  classical
  obtain ⟨A,B,hA,hB,hac,hbc,hleft,hright⟩ :=
    bicore_of_dense G X Y a b hX hY hdense
  let part : Bool → Finset V := fun c => if c then B else A
  have hd : Disjoint A B := hdis.mono hA hB
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  apply oriented_order_embedding G T side part horder ?_ ?_ ?_ v
  · intro c d h
    cases c <;> cases d <;> simp_all [part,hd,hd.symm]
  · intro c
    cases c
    · simpa only [part, Bool.false_eq_true, if_false] using ha.trans hac
    · simpa only [part, if_true] using hb.trans hbc
  · intro c w hw
    cases c
    · exact hb.trans (hleft w (by simpa [part] using hw))
    · exact ha.trans (hright w (by simpa [part] using hw))

#print axioms oriented_order_embedding
#print axioms oriented_embedding_of_dense
end Erdos580
