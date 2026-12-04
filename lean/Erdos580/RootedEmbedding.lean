import Erdos580.OrderedEmbedding

namespace Erdos580

private def rootPrefixSet (t i : Nat) : Finset (Fin t) :=
  Finset.univ.filter (fun x => x.val < i)

private theorem mem_rootPrefixSet {t i : Nat} (x : Fin t) :
    x ∈ rootPrefixSet t i ↔ x.val < i := by simp [rootPrefixSet]

/-- A greedy insertion proof for a tree supplied in parent-before-child order.
    Only the size of the corresponding color class is charged to each host part. -/
theorem rooted_oriented_order_embedding {V : Type*} [Fintype V] [DecidableEq V]
    {t : Nat} (G : SimpleGraph V) (T : SimpleGraph (Fin t))
    (side : Fin t → Bool) (part : Bool → Finset V)
    (horder : OrderedTree T side)
    (hdis : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (hsize : ∀ b, (colorClass side b).card ≤ (part b).card)
    (hdeg : ∀ b v, v ∈ part b →
      (colorClass side (!b)).card ≤ cutDegree G (part (!b)) v)
    (v0 : V) (hroot : ∀ u : Fin t, u.val = 0 → v0 ∈ part (side u)) :
    ∃ f : Fin t → V, Function.Injective f ∧
      (∀ u v, T.Adj u v → G.Adj (f u) (f v)) ∧
      (∀ u, f u ∈ part (side u)) ∧ (∀ u, u.val = 0 → f u = v0) := by
  classical
  have go : ∀ i : Nat, i ≤ t → ∃ f : Fin t → V,
      Set.InjOn f (rootPrefixSet t i : Set (Fin t)) ∧
      (∀ u ∈ rootPrefixSet t i, f u ∈ part (side u)) ∧
      (∀ u ∈ rootPrefixSet t i, ∀ v ∈ rootPrefixSet t i,
        T.Adj u v → G.Adj (f u) (f v)) ∧
      (∀ u ∈ rootPrefixSet t i, u.val = 0 → f u = v0) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨fun _ => v0, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have h := (mem_rootPrefixSet u).mp hu
        omega
      · intro u hu
        have h := (mem_rootPrefixSet u).mp hu
        omega
      · intro u hu
        have h := (mem_rootPrefixSet u).mp hu
        omega
      · intro u hu hzero
        rfl
    | succ i ih =>
      intro hi
      have hit : i < t := by omega
      obtain ⟨f,hf,hpart,hedge,hfixed⟩ := ih (by omega)
      let x : Fin t := ⟨i,hit⟩
      let P := rootPrefixSet t i
      have hx : x ∉ P := by
        change x ∉ rootPrefixSet t i
        rw [mem_rootPrefixSet]
        exact Nat.lt_irrefl i
      have hprefix : rootPrefixSet t (i+1) = insert x P := by
        ext w
        simp only [mem_rootPrefixSet, Finset.mem_insert, P]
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
          (∀ y ∈ P, T.Adj x y → G.Adj z (f y)) ∧ (x.val = 0 → z = v0) := by
        by_cases hi0 : i = 0
        · have hempty : P = ∅ := by
            ext y
            simp [P,rootPrefixSet,hi0]
          refine ⟨v0,hroot x hi0,?_,?_,fun _ => rfl⟩
          · simp [U,R,hempty]
          · intro y hy
            rw [hempty] at hy
            simp at hy
        · by_cases hprev : ∃ y ∈ P, T.Adj x y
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
            refine ⟨z,hza.2,hfree,?_,?_⟩
            · intro y hy hxy
              have hpv : p.val < x.val := (mem_rootPrefixSet p).mp hp
              have hyv : y.val < x.val := (mem_rootPrefixSet y).mp hy
              have he := horder.2 x p y hpv hyv hxp hxy
              subst y
              exact G.symm ((mem_neighbors_iff G (f p) z).mp hza.1)
            · intro hzero
              exact False.elim (hi0 hzero)
          · obtain ⟨z,hz,hfree⟩ := free_neighbor (part (side x)) U
              (lt_of_lt_of_le hsmall (hsize (side x)))
            exact ⟨z,hz,hfree,(fun y hy hxy => False.elim (hprev ⟨y,hy,hxy⟩)),
              fun hzero => False.elim (hi0 hzero)⟩
      obtain ⟨z,hzp,hzU,hzadj,hzroot⟩ := hz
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
      refine ⟨g,?_,?_,?_,?_⟩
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
      · rw [hprefix]
        intro u hu hzero
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact gx.trans (hzroot hzero)
        · exact (gP u hu).trans (hfixed u hu hzero)
  obtain ⟨f,hf,hpart,he,hfixed⟩ := go t le_rfl
  have hall : ∀ x : Fin t, x ∈ rootPrefixSet t t :=
    fun x => (mem_rootPrefixSet x).mpr x.isLt
  refine ⟨f,?_,?_,?_,?_⟩
  · intro u v h
    exact hf (hall u) (hall v) h
  · intro u v huv
    exact he u (hall u) v (hall v) huv
  · intro u
    exact hpart u (hall u)
  · intro u hu
    exact hfixed u (hall u) hu


#print axioms rooted_oriented_order_embedding
end Erdos580
