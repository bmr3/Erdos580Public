import Erdos580.EdgeCounts
import Erdos580.EqualityCliques

namespace Erdos580.Equality

private def placed (t i : Nat) : Finset (Fin t) :=
  Finset.univ.filter (fun x => x.val < i)

private theorem mem_placed {t i : Nat} (x : Fin t) :
    x ∈ placed t i ↔ x.val < i := by simp [placed]

private theorem placed_card_le (t i : Nat) : (placed t i).card ≤ i := by
  let e : ↥(placed t i) → Fin i := fun x =>
    ⟨x.val.val,(mem_placed x.val).mp x.property⟩
  have hi : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun z : Fin i => z.val) h
  simpa using Fintype.card_le_of_injective e hi

/-- The greedy argument in Step 3 of Riordan--Scott. With labels 0,1,2
already embedded along an induced P3, and the last vertex a leaf
attached to 0, degree t-2 suffices. All ordering hypotheses concern
only the target, so can be checked by finite certificates. -/
theorem contains_of_seeded_regular_order {V : Type*} [Fintype V] [DecidableEq V]
    {t : Nat} (ht : 4 ≤ t) (G : SimpleGraph V) (T : SimpleGraph (Fin t))
    (hdegree : ∀ v, t-2 ≤ (neighbors G v).card)
    (f0 : Fin t → V)
    (hseedI : Set.InjOn f0 (placed t 3 : Set (Fin t)))
    (hseedE : ∀ u ∈ placed t 3, ∀ v ∈ placed t 3,
      T.Adj u v → G.Adj (f0 u) (f0 v))
    (hnonadj : ¬ G.Adj (f0 ⟨0,by omega⟩) (f0 ⟨2,by omega⟩))
    (hparent : ∀ x : Fin t, 3 ≤ x.val →
      ∃ p : Fin t, p.val < x.val ∧ T.Adj x p ∧
        ∀ y : Fin t, y.val < x.val → T.Adj x y → y=p)
    (hlast : ∀ x p : Fin t, x.val+1=t → T.Adj x p → p.val=0) :
    Contains G T := by
  classical
  let u0 : Fin t := ⟨0,by omega⟩
  let u2 : Fin t := ⟨2,by omega⟩
  have go : ∀ j : Nat, j+3≤t → ∃ f : Fin t → V,
      Set.InjOn f (placed t (j+3) : Set (Fin t)) ∧
      (∀ u ∈ placed t (j+3), ∀ v ∈ placed t (j+3),
        T.Adj u v → G.Adj (f u) (f v)) ∧
      (∀ u ∈ placed t 3, f u=f0 u) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨f0,hseedI,hseedE,fun _ _ => rfl⟩
    | succ j ih =>
      intro hj
      let i := j+3
      have hi : i<t := by dsimp [i]; omega
      obtain ⟨f,hfi,hfe,hkeep⟩ := ih (by omega)
      let P := placed t i
      let x : Fin t := ⟨i,hi⟩
      have hx : x ∉ P := by
        intro hm
        have h := (mem_placed x).mp hm
        exact (Nat.lt_irrefl i) h
      have hprefix : placed t (j+1+3) = insert x P := by
        ext y
        simp only [mem_placed,Finset.mem_insert,P]
        constructor
        · intro hy
          by_cases he : y.val=i
          · exact Or.inl (Fin.ext he)
          · right
            dsimp [i] at *
            omega
        · rintro (rfl | hy)
          · change i<j+1+3
            dsimp [i]
            omega
          · dsimp [i] at *
            omega
      obtain ⟨p,hp,hxp,huniq⟩ := hparent x (by change 3≤j+3; omega)
      have hpP : p ∈ P := (mem_placed p).mpr hp
      let R := P.filter (fun y => G.Adj (f p) (f y))
      have hRsub : R ⊆ P.erase p := by
        intro y hy
        obtain ⟨hyP,hyadj⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨?_,hyP⟩
        rintro rfl
        exact hyadj.ne rfl
      have hPcard := placed_card_le t i
      have hRcard : R.card < t - 2 := by
        by_cases he : i+1=t
        · have hp0 : p=u0 := Fin.ext (hlast x p he hxp)
          have h2P : u2 ∈ P := by
            apply (mem_placed u2).mpr
            change 2<j+3
            omega
          have h20 : u2≠p := by
            rw [hp0]
            intro h
            have h' := congrArg (fun z : Fin t => z.val) h
            exact (by decide : (2:Nat) ≠ 0) h'
          have h2R : u2 ∉ R := by
            intro h
            have ha := (Finset.mem_filter.mp h).2
            rw [hp0,hkeep u0 ((mem_placed u0).mpr (show (0 : Nat) < 3 by decide)),
              hkeep u2 ((mem_placed u2).mpr (show (2 : Nat) < 3 by decide))] at ha
            exact hnonadj ha
          have hsub : R ⊆ (P.erase p).erase u2 := by
            intro y hy
            refine Finset.mem_erase.mpr ⟨?_,hRsub hy⟩
            rintro rfl
            exact h2R hy
          have h2erase : u2 ∈ P.erase p := Finset.mem_erase.mpr ⟨h20,h2P⟩
          have hc := Finset.card_le_card hsub
          have hpc : 2≤P.card := by
            have h1 := Finset.card_pos.mpr ⟨u2,h2erase⟩
            rw [Finset.card_erase_of_mem hpP] at h1
            omega
          rw [Finset.card_erase_of_mem h2erase,Finset.card_erase_of_mem hpP] at hc
          have hPc : P.card ≤ i := hPcard
          omega
        · have hc := Finset.card_le_card hRsub
          rw [Finset.card_erase_of_mem hpP] at hc
          have hPc : P.card ≤ i := hPcard
          omega
      let U := R.image f
      have hU : U.card≤R.card := Finset.card_image_le
      obtain ⟨z,hz,hzU⟩ := free_neighbor (neighbors G (f p)) U
        (lt_of_lt_of_le (lt_of_le_of_lt hU hRcard) (hdegree (f p)))
      have hza := (mem_neighbors_iff G (f p) z).mp hz
      have hzfree : ∀ y ∈ P, z≠f y := by
        intro y hy he
        apply hzU
        refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩,he.symm⟩
        rw [← he]
        exact hza
      let g := Function.update f x z
      have gx : g x=z := by simp [g]
      have gP : ∀ y ∈ P, g y=f y := by
        intro y hy
        have hne : y≠x := fun he => hx (he ▸ hy)
        simp [g,Function.update_of_ne hne]
      have hzadj : ∀ y ∈ P, T.Adj x y → G.Adj z (f y) := by
        intro y hy hay
        have he := huniq y ((mem_placed y).mp hy) hay
        subst y
        exact G.symm hza
      refine ⟨g,?_,?_,?_⟩
      · rw [hprefix]
        intro u hu v hv huv
        change u ∈ insert x P at hu
        change v ∈ insert x P at hv
        rcases Finset.mem_insert.mp hu with hux | huP
        · subst u
          rcases Finset.mem_insert.mp hv with hvx | hvP
          · subst v
            rfl
          · exact False.elim (hzfree v hvP (by simpa only [gx,gP v hvP] using huv))
        · rcases Finset.mem_insert.mp hv with hvx | hvP
          · subst v
            exact False.elim (hzfree u huP (by simpa only [gx,gP u huP] using huv.symm))
          · exact hfi huP hvP (by simpa only [gP u huP,gP v hvP] using huv)
      · rw [hprefix]
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hux | huP
        · subst u
          rcases Finset.mem_insert.mp hv with hvx | hvP
          · subst v
            exact False.elim (huv.ne rfl)
          · rw [gx,gP v hvP]
            exact hzadj v hvP huv
        · rcases Finset.mem_insert.mp hv with hvx | hvP
          · subst v
            rw [gP u huP,gx]
            exact G.symm (hzadj u huP (T.symm huv))
          · rw [gP u huP,gP v hvP]
            exact hfe u huP v hvP huv
      · intro u hu
        have huP : u ∈ P := (mem_placed u).mpr (by
          have hh := (mem_placed u).mp hu
          dsimp [i]
          omega)
        exact (gP u huP).trans (hkeep u hu)
  obtain ⟨f,hfi,hfe,_⟩ := go (t-3) (by omega)
  have he : t-3+3=t := by omega
  rw [he] at hfi hfe
  have hall : ∀ u : Fin t, u ∈ placed t t := fun u => (mem_placed u).mpr u.isLt
  exact ⟨f,fun u v h => hfi (hall u) (hall v) h,
    fun {u v} h => hfe u (hall u) v (hall v) h⟩

/-- If the target admits the required order, an absent copy in a regular
host forces every pair of distinct neighbors to be adjacent. The first
three labels must themselves induce a subgraph of a 3-vertex path. -/
theorem no_inducedP3_of_regular_ordered_free {V : Type*}
    [Fintype V] [DecidableEq V] {t : Nat} (ht : 4≤t)
    (G : SimpleGraph V) (T : SimpleGraph (Fin t))
    (hdegree : ∀ v, t-2≤(neighbors G v).card)
    (hseed : ∀ u v : Fin t, u.val<3 → v.val<3 → T.Adj u v →
      u.val+1=v.val ∨ v.val+1=u.val)
    (hparent : ∀ x : Fin t, 3≤x.val →
      ∃ p : Fin t, p.val<x.val ∧ T.Adj x p ∧
        ∀ y : Fin t, y.val<x.val → T.Adj x y → y=p)
    (hlast : ∀ x p : Fin t, x.val+1=t → T.Adj x p → p.val=0)
    (hfree : ¬ Contains G T) :
    ∀ x y z, G.Adj x y → G.Adj y z → x≠z → G.Adj x z := by
  classical
  intro x y z hxy hyz hxz
  by_contra hn
  let f : Fin t → V := fun u => if u.val=0 then x else if u.val=1 then y else z
  apply hfree (contains_of_seeded_regular_order ht G T hdegree f ?_ ?_ ?_ hparent hlast)
  · intro u hu v hv huv
    change u ∈ placed t 3 at hu
    change v ∈ placed t 3 at hv
    have hu' := (mem_placed u).mp hu
    have hv' := (mem_placed v).mp hv
    apply Fin.ext
    have huCases : u.val=0 ∨ u.val=1 ∨ u.val=2 := by omega
    have hvCases : v.val=0 ∨ v.val=1 ∨ v.val=2 := by omega
    rcases huCases with hu0 | hu1 | hu2 <;>
      rcases hvCases with hv0 | hv1 | hv2 <;>
      simp_all [f, hxy.ne, hyz.ne, hxz, Ne.symm hxy.ne, Ne.symm hyz.ne, Ne.symm hxz]
  · intro u hu v hv ha
    have hu' := (mem_placed u).mp hu
    have hv' := (mem_placed v).mp hv
    have h := hseed u v hu' hv' ha
    have hc : (u.val=0 ∧ v.val=1) ∨ (u.val=1 ∧ v.val=0) ∨
        (u.val=1 ∧ v.val=2) ∨ (u.val=2 ∧ v.val=1) := by omega
    rcases hc with h | h | h | h
    · simpa [f,h.1,h.2] using hxy
    · simpa [f,h.1,h.2] using G.symm hxy
    · simpa [f,h.1,h.2] using hyz
    · simpa [f,h.1,h.2] using G.symm hyz
  · simpa [f] using hn

#print axioms contains_of_seeded_regular_order
#print axioms no_inducedP3_of_regular_ordered_free
end Erdos580.Equality
