import Erdos580.CircumferenceEquality
import Erdos580.CircumferenceStability

namespace Erdos580
open GraphConnection
open scoped BigOperators

/-- With at most one edge of deficit at order 13, Woodall's deletion
has size six and all its edges run inside a seven-vertex support.
The remaining seven vertices have at least twenty edges. -/
theorem near_two_clique_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 41≤edgeCount G)
    (hfree : CircumferenceLE G 7) :
    ∃ W B : Finset V, W.card=6 ∧ B.card=7 ∧ Disjoint W B ∧
      ∃ y∈B, ∀ x∈W, ∀ z∈B, G.Adj x z → z=y := by
  classical
  let A : Finset V := Finset.univ
  have hA : A.card=13 := by simp [A,hn]
  have hAp : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcount : cutEdges G A A=2*edgeCount G := by
    change cutEdges G Finset.univ Finset.univ=2*edgeCount G
    unfold cutEdges cutDegree
    simp only [Finset.inter_univ,neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  have hpos : ∀ x∈A, 0<cutDegree G A x := by
    intro x hx
    by_contra h
    let B := A.erase x
    have hc : B.card=12 := by rw [Finset.card_erase_of_mem hx,hA]
    have hb := circumference_edge_bound G 7 hfree B (Finset.card_pos.mp (by omega))
    have h1 := cutEdges_erase_left G A A x hx
    have h2 := cutEdges_erase_right G B A x hx
    change cutEdges G B A+cutDegree G A x=cutEdges G A A at h1
    change cutEdges G B B+cutDegree G B x=cutEdges G B A at h2
    have hd := cutDegree_mono_set G x (Finset.erase_subset x A)
    change cutDegree G B x≤cutDegree G A x at hd
    omega
  obtain ⟨W,X,hWX,hXA,hWp,hBp,hwlt,hXcap,hdegree,hcovered,hcost⟩ :=
    woodall_stability_detail G 7 hfree A hAp hpos
  let B := A \ W
  have hWA := hWX.trans hXA
  have hBcard : B.card=A.card-W.card := Finset.card_sdiff_of_subset hWA
  have hwp := Finset.card_pos.mpr hWp
  have hbp : 0<B.card := Finset.card_pos.mpr hBp
  have hb := circumference_edge_bound G 7 hfree B hBp
  have h1 := cutEdges_split_right G A A W hWA
  have h2 := cutEdges_split_right G B A W hWA
  change cutEdges G A A=cutEdges G A W+cutEdges G A B at h1
  change cutEdges G B A=cutEdges G B W+cutEdges G B B at h2
  rw [cutEdges_symm G A W,cutEdges_symm G A B] at h1
  rw [cutEdges_symm G B W] at h2
  have hcost' : cutEdges G W A+cutEdges G W B≤X.card*W.card := hcost
  have hmul := Nat.mul_le_mul_right W.card hXcap
  have hadd : W.card+(B.card-1)=A.card-1 := by omega
  have hsum : 7*W.card+7*(B.card-1)=7*(A.card-1) := by rw [← Nat.mul_add,hadd]
  have hBnear : 7*(B.card-1)≤cutEdges G B B+2 := by omega
  have hBsize : B.card≤2*7-2 := by omega
  have hsmall := circumference_small_deficit G 7 2 (Or.inl rfl) (by decide) (by decide) hfree B hBp hBsize hBnear
  have hB7 : B.card=7 := by rcases hsmall with h|h <;> omega
  have hW6 : W.card=6 := by omega
  have hX7 : X.card=7 := by
    by_contra h
    have hx6 : X.card≤6 := by omega
    have hm6 := Nat.mul_le_mul_right W.card hx6
    omega
  have hY : (X \ W).card=1 := by rw [Finset.card_sdiff_of_subset hWX,hX7,hW6]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hY
  have hyY : y∈X \ W := by rw [hy]; simp
  obtain ⟨hyX,hyW⟩ := Finset.mem_sdiff.mp hyY
  have hyB : y∈B := Finset.mem_sdiff.mpr ⟨hXA hyX,hyW⟩
  have hd : Disjoint W B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    exact (Finset.mem_sdiff.mp hxB).2 hx
  refine ⟨W,B,hW6,hB7,hd,y,hyB,?_⟩
  intro x hx z hz haz
  obtain ⟨hzA,hzW⟩ := Finset.mem_sdiff.mp hz
  have hzX := hcovered x hx (Finset.mem_inter.mpr ⟨(mem_neighbors_iff G x z).mpr haz,hzA⟩)
  have hzY : z∈X \ W := Finset.mem_sdiff.mpr ⟨hzX,hzW⟩
  rw [hy,Finset.mem_singleton] at hzY
  exact hzY

private theorem two_clique_complete_pairs :
    ∀ i j : Fin 13, i≠j →
      ((i.val < 7 ∧ j.val < 7) ∨ (7 ≤ i.val ∧ 7 ≤ j.val) ∨
        (i=6 ∧ 7 ≤ j.val) ∨ (j=6 ∧ 7 ≤ i.val)) →
      (pattern 13 twoClique7Edges).Adj i j := by native_decide

theorem near_two_clique_relabel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13)
    (W B : Finset V) (hW : W.card=6) (hB : B.card=7) (hd : Disjoint W B)
    (y : V) (hy : y∈B)
    (hcross : ∀ x∈W, ∀ z∈B, G.Adj x z → z=y) :
    ∃ e : Fin 13 ≃ V, G.comap e ≤ pattern 13 twoClique7Edges := by
  classical
  let e : Fin 7 ≃ (B : Set V) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm
  let a := e.symm ⟨y,hy⟩
  let eb : Fin 7 ≃ (B : Set V) := (Equiv.swap 6 a).trans e
  let ew : Fin 6 ≃ (W : Set V) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe W).trans hW)).symm
  have hroot : (eb 6).val=y := by
    change (e (Equiv.swap 6 a 6)).val=y
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  let f : Fin 13 → V := fun i =>
    if h : i.val<7 then (eb ⟨i.val,h⟩).val
    else (ew ⟨i.val-7,by have hi := i.isLt; omega⟩).val
  have hbmem (i : Fin 13) (hi : i.val<7) : f i∈B := by
    simp only [f,dif_pos hi]
    exact (eb ⟨i.val,hi⟩).property
  have hwmem (i : Fin 13) (hi : ¬ i.val<7) : f i∈W := by
    simp only [f,dif_neg hi]
    exact (ew ⟨i.val-7,by have h := i.isLt; omega⟩).property
  have h6 : f 6=y := by
    change f ⟨6,by decide⟩=y
    simpa only [f,dif_pos (by decide : 6<7)] using hroot
  have hinj : Function.Injective f := by
    intro i j he
    by_cases hi : i.val<7 <;> by_cases hj : j.val<7
    · have hh : (eb ⟨i.val,hi⟩).val=(eb ⟨j.val,hj⟩).val := by simpa only [f,dif_pos hi,dif_pos hj] using he
      exact Fin.ext (congrArg (fun x : Fin 7 => x.val) (eb.injective (Subtype.ext hh)))
    · exact False.elim (Finset.disjoint_left.mp hd (hwmem j hj) (he ▸ hbmem i hi))
    · exact False.elim (Finset.disjoint_left.mp hd (hwmem i hi) (he.symm ▸ hbmem j hj))
    · have hh : (ew ⟨i.val-7,by have h := i.isLt; omega⟩).val =
          (ew ⟨j.val-7,by have h := j.isLt; omega⟩).val := by simpa only [f,dif_neg hi,dif_neg hj] using he
      have hv := congrArg (fun x : Fin 6 => x.val) (ew.injective (Subtype.ext hh))
      apply Fin.ext
      change i.val-7=j.val-7 at hv
      omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,by simp [hn]⟩
  let e' := Equiv.ofBijective f hbij
  refine ⟨e',?_⟩
  intro i j h
  have hadj : G.Adj (f i) (f j) := h
  have hne : i≠j := fun he => hadj.ne (congrArg f he)
  apply two_clique_complete_pairs i j hne
  by_cases hi : i.val<7 <;> by_cases hj : j.val<7
  · exact Or.inl ⟨hi,hj⟩
  · have hiy : f i=y := hcross _ (hwmem j hj) _ (hbmem i hi) (G.symm hadj)
    have hi6 : i=6 := hinj (hiy.trans h6.symm)
    exact Or.inr (Or.inr (Or.inl ⟨hi6,by omega⟩))
  · have hjy : f j=y := hcross _ (hwmem i hi) _ (hbmem j hj) hadj
    have hj6 : j=6 := hinj (hjy.trans h6.symm)
    exact Or.inr (Or.inr (Or.inr ⟨hj6,by omega⟩))
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)

def nearTwoClique7 (a b : Fin 13) : SimpleGraph (Fin 13) where
  Adj u v := (pattern 13 twoClique7Edges).Adj u v ∧ ¬ ((u=a ∧ v=b) ∨ (u=b ∧ v=a))
  symm := by
    intro u v h
    refine ⟨(pattern 13 twoClique7Edges).symm h.1,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.2 (Or.inr ⟨rfl,rfl⟩)
    · exact h.2 (Or.inl ⟨rfl,rfl⟩)
  loopless := ⟨fun u h => h.1.ne rfl⟩

instance nearTwoClique7_decidable (a b : Fin 13) : DecidableRel (nearTwoClique7 a b).Adj := by
  intro u v
  change Decidable ((pattern 13 twoClique7Edges).Adj u v ∧ ¬ ((u=a ∧ v=b) ∨ (u=b ∧ v=a)))
  infer_instance

private theorem two_clique_edge_count : (pattern 13 twoClique7Edges).edgeFinset.card = 42 := by native_decide

/-- A labeled subgraph of the double clique with at least 41 edges
contains the double clique after deleting at most one edge. -/
theorem near_two_clique_one_missing (H : SimpleGraph (Fin 13))
    (hle : H≤pattern 13 twoClique7Edges) (hm : 41≤edgeCount H) :
    ∃ a b : Fin 13, nearTwoClique7 a b≤H := by
  classical
  let F := pattern 13 twoClique7Edges
  let D := F.edgeFinset \ H.edgeFinset
  have hsub : H.edgeFinset⊆F.edgeFinset := SimpleGraph.edgeFinset_mono hle
  have hD : D.card≤1 := by
    change (F.edgeFinset \ H.edgeFinset).card≤1
    rw [Finset.card_sdiff_of_subset hsub]
    have hF : F.edgeFinset.card = 42 := by
      change (pattern 13 twoClique7Edges).edgeFinset.card = 42
      exact two_clique_edge_count
    change 41≤H.edgeFinset.card at hm
    omega
  by_cases h : ∃ a b : Fin 13, F.Adj a b ∧ ¬ H.Adj a b
  · obtain ⟨a,b,hab,hn⟩ := h
    refine ⟨a,b,?_⟩
    have hd : s(a,b)∈D := by
      apply Finset.mem_sdiff.mpr
      constructor
      · simpa using hab
      · simpa using hn
    intro u v huv
    by_contra hnot
    have hd' : s(u,v)∈D := by
      apply Finset.mem_sdiff.mpr
      constructor
      · simpa using huv.1
      · simpa using hnot
    have he : s(u,v)=s(a,b) := (Finset.card_le_one.mp hD) _ hd' _ hd
    exact huv.2 (Sym2.eq_iff.mp he)
  · refine ⟨0,0,?_⟩
    intro u v huv
    by_contra hnot
    exact h ⟨u,v,huv.1,hnot⟩

theorem dense13_cycle8_or_near_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=13) (hm : 41≤edgeCount G) :
    (∃ (c : Nat) (hc : 0<c) (p : Fin c → V), 8≤c ∧ CycleSequence G hc p) ∨
    (∃ (e : Fin 13 ≃ V) (a b : Fin 13), nearTwoClique7 a b≤G.comap e) := by
  classical
  by_cases hfree : CircumferenceLE G 7
  · right
    obtain ⟨W,B,hW,hB,hd,y,hy,hcross⟩ := near_two_clique_parts G hn hm hfree
    obtain ⟨e,he⟩ := near_two_clique_relabel G hn W B hW hB hd y hy hcross
    obtain ⟨a,b,hab⟩ := near_two_clique_one_missing (G.comap e) he
      (by rw [edgeCount_comap_equiv]; exact hm)
    exact ⟨e,a,b,hab⟩
  · left
    unfold CircumferenceLE at hfree
    push_neg at hfree
    obtain ⟨c,hc,h7,p,hp⟩ := hfree
    exact ⟨c,hc,p,by omega,hp⟩

#print axioms near_two_clique_parts
#print axioms dense13_cycle8_or_near_cliques
end Erdos580
