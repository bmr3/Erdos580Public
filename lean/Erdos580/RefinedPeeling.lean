import Erdos580.BipartitePeeling

namespace Erdos580
open scoped BigOperators
section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cutDegree_mono_set (G : SimpleGraph V) (x : V)
    {A B : Finset V} (h : A ⊆ B) :
    cutDegree G A x ≤ cutDegree G B x := by
  unfold cutDegree
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,h (Finset.mem_inter.mp hy).2⟩

theorem cutEdges_split_right (G : SimpleGraph V) (X Y Z : Finset V)
    (h : Z ⊆ Y) :
    cutEdges G X Y = cutEdges G X Z + cutEdges G X (Y \ Z) := by
  classical
  rw [cutEdges_symm G X Y, cutEdges_symm G X Z, cutEdges_symm G X (Y \ Z)]
  unfold cutEdges
  exact (Finset.sum_sdiff h).symm.trans (Nat.add_comm _ _)

theorem cutEdges_degree_upper (G : SimpleGraph V) (X Y : Finset V)
    (d : Nat) (h : ∀ y ∈ Y, cutDegree G X y ≤ d) :
    cutEdges G X Y ≤ d * Y.card := by
  classical
  rw [cutEdges_symm]
  unfold cutEdges
  calc
    (∑ y ∈ Y, cutDegree G X y) ≤ ∑ y ∈ Y, d := Finset.sum_le_sum h
    _ = d * Y.card := by simp [Nat.mul_comm]

theorem cutEdges_degree_lower (G : SimpleGraph V) (X Y : Finset V)
    (d : Nat) (h : ∀ y ∈ Y, d ≤ cutDegree G X y) :
    d * Y.card ≤ cutEdges G X Y := by
  classical
  rw [cutEdges_symm]
  unfold cutEdges
  calc
    d * Y.card = ∑ y ∈ Y, d := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ Y, cutDegree G X y := Finset.sum_le_sum h

/-- The exact finite compatibility inequalities of manuscript (6), in
shifted thresholds a,b and D (the actual good threshold is D+1).
The missing tree-specific implication is the absence of the filtered bicore. -/
theorem degree_compatibility (G : SimpleGraph V) (X Y : Finset V)
    (a b D U : Nat) (hX : a ≤ X.card)
    (hcap : ∀ y ∈ Y, cutDegree G X y ≤ U) :
    let Z := Y.filter (fun y => D < cutDegree G X y)
    ¬ HasBicore G X Z a b →
    (D+1)*Z.card ≤ cutEdges G X Y ∧
    (U ≤ D → Z.card = 0) ∧
    cutEdges G X Y ≤ U*Z.card + min U D*(Y.card-Z.card) ∧
    cutEdges G X Y ≤
      min (U*Z.card) (if b ≤ Z.card then b*X.card+a*Z.card-a*b
        else X.card*Z.card) + min U D*(Y.card-Z.card) := by
  classical
  dsimp only
  let Z := Y.filter (fun y => D < cutDegree G X y)
  change ¬ HasBicore G X Z a b →
    (D+1)*Z.card ≤ cutEdges G X Y ∧
    (U ≤ D → Z.card = 0) ∧
    cutEdges G X Y ≤ U*Z.card + min U D*(Y.card-Z.card) ∧
    cutEdges G X Y ≤
      min (U*Z.card) (if b ≤ Z.card then b*X.card+a*Z.card-a*b
        else X.card*Z.card) + min U D*(Y.card-Z.card)
  intro hn
  have hs : Z ⊆ Y := Finset.filter_subset _ _
  have hsplit := cutEdges_split_right G X Y Z hs
  have hhi := cutEdges_degree_upper G X Z U (fun y hy => hcap y (hs hy))
  have hlo : cutEdges G X (Y \ Z) ≤ min U D*(Y.card-Z.card) := by
    have h := cutEdges_degree_upper G X (Y \ Z) (min U D) (by
      intro y hy
      obtain ⟨hyY,hyZ⟩ := Finset.mem_sdiff.mp hy
      apply le_min
      · exact hcap y hyY
      · by_contra hh
        exact hyZ (Finset.mem_filter.mpr ⟨hyY,by omega⟩))
    simpa only [Finset.card_sdiff_of_subset hs] using h
  have hge := cutEdges_degree_lower G X Z (D+1) (by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    omega)
  have hzero : U ≤ D → Z.card = 0 := by
    intro h
    by_contra hz
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have h' := (Finset.mem_filter.mp hy).2
    have h'' := hcap y (hs hy)
    omega
  have hr : cutEdges G X Z ≤
      if b ≤ Z.card then b*X.card+a*Z.card-a*b else X.card*Z.card := by
    by_cases hb : b ≤ Z.card
    · simp only [if_pos hb]
      have h := rectangular_peeling G X Z a b hX hb hn
      omega
    · simp only [if_neg hb]
      exact cutEdges_le_product G X Z
  have hm : cutEdges G X Z ≤ min (U*Z.card)
      (if b ≤ Z.card then b*X.card+a*Z.card-a*b else X.card*Z.card) :=
    le_min hhi hr
  exact ⟨by omega,hzero,by omega,by omega⟩

/-- A surviving bicore with the losses charged at each deletion.
The additional right-degree certificate is needed for the one-leaf bound. -/
theorem peeling_survivor (G : SimpleGraph V) (X Y : Finset V)
    (a b : Nat) (hc : HasBicore G X Y a b) :
    ∃ A B : Finset V, A ⊆ X ∧ B ⊆ Y ∧
      a+1 ≤ A.card ∧ b+1 ≤ B.card ∧
      (∀ x ∈ A, b+1 ≤ cutDegree G B x) ∧
      (∀ y ∈ B, a+1 ≤ cutDegree G A y) ∧
      cutEdges G X Y ≤ cutEdges G A B + b*(X.card-A.card)+a*(Y.card-B.card) ∧
      (∀ y ∈ Y \ B, cutDegree G A y ≤ a) := by
  classical
  have go : ∀ n : Nat, ∀ X Y : Finset V, X.card+Y.card=n →
      HasBicore G X Y a b →
      ∃ A B : Finset V, A ⊆ X ∧ B ⊆ Y ∧
        a+1 ≤ A.card ∧ b+1 ≤ B.card ∧
        (∀ x ∈ A, b+1 ≤ cutDegree G B x) ∧
        (∀ y ∈ B, a+1 ≤ cutDegree G A y) ∧
        cutEdges G X Y ≤ cutEdges G A B+b*(X.card-A.card)+a*(Y.card-B.card) ∧
        (∀ y ∈ Y \ B, cutDegree G A y ≤ a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X Y hn hc
      obtain ⟨C,D,hC,hD,hc,hd,hcd,hdc⟩ := hc
      have hxsize : a+1 ≤ X.card := hc.trans (Finset.card_le_card hC)
      have hysize : b+1 ≤ Y.card := hd.trans (Finset.card_le_card hD)
      by_cases hl : ∀ x ∈ X, b+1 ≤ cutDegree G Y x
      · by_cases hr : ∀ y ∈ Y, a+1 ≤ cutDegree G X y
        · refine ⟨X,Y,Finset.Subset.refl _,Finset.Subset.refl _,hxsize,hysize,hl,hr,?_,?_⟩
          · simp
          · simp
        · push_neg at hr
          obtain ⟨y,hy,hydeg⟩ := hr
          have hyD : y ∉ D := by
            intro hm
            have h1 := hdc y hm
            have h2 := cutDegree_mono_set G y hC
            omega
          have hD' : D ⊆ Y.erase y := by
            intro z hz
            refine Finset.mem_erase.mpr ⟨?_,hD hz⟩
            intro he
            exact hyD (he ▸ hz)
          have hycard : (Y.erase y).card+1=Y.card := by
            rw [Finset.card_erase_of_mem hy]
            omega
          obtain ⟨A,B,hA,hB,ha,hb,hleft,hright,hbudget,hremoved⟩ :=
            ih _ (show X.card+(Y.erase y).card<n by omega) X (Y.erase y) rfl
              ⟨C,D,hC,hD',hc,hd,hcd,hdc⟩
          have hB' := hB.trans (Finset.erase_subset y Y)
          have hbcard := Finset.card_le_card hB
          have he := cutEdges_erase_right G X Y y hy
          have hdiff : (Y.erase y).card-B.card+1=Y.card-B.card := by omega
          have hmul : a*((Y.erase y).card-B.card)+a=a*(Y.card-B.card) := by
            rw [← Nat.mul_add_one, hdiff]
          refine ⟨A,B,hA,hB',ha,hb,hleft,hright,by omega,?_⟩
          intro z hz
          obtain ⟨hzY,hzB⟩ := Finset.mem_sdiff.mp hz
          by_cases hzEq : z=y
          · subst z
            have h := cutDegree_mono_set G y hA
            omega
          · exact hremoved z (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzEq,hzY⟩,hzB⟩)
      · push_neg at hl
        obtain ⟨x,hx,hxdeg⟩ := hl
        have hxC : x ∉ C := by
          intro hm
          have h1 := hcd x hm
          have h2 := cutDegree_mono_set G x hD
          omega
        have hC' : C ⊆ X.erase x := by
          intro z hz
          refine Finset.mem_erase.mpr ⟨?_,hC hz⟩
          intro he
          exact hxC (he ▸ hz)
        have hxcard : (X.erase x).card+1=X.card := by
          rw [Finset.card_erase_of_mem hx]
          omega
        obtain ⟨A,B,hA,hB,ha,hb,hleft,hright,hbudget,hremoved⟩ :=
          ih _ (show (X.erase x).card+Y.card<n by omega) (X.erase x) Y rfl
            ⟨C,D,hC',hD,hc,hd,hcd,hdc⟩
        have hA' := hA.trans (Finset.erase_subset x X)
        have hacard := Finset.card_le_card hA
        have he := cutEdges_erase_left G X Y x hx
        have hdiff : (X.erase x).card-A.card+1=X.card-A.card := by omega
        have hmul : b*((X.erase x).card-A.card)+b=b*(X.card-A.card) := by
          rw [← Nat.mul_add_one, hdiff]
        exact ⟨A,B,hA',hB,ha,hb,hleft,hright,by omega,hremoved⟩
  exact go _ X Y rfl hc

/-- Section 3.3: if a set A of at least a vertices has at least k-a+1
low-side neighbors at each vertex and no good neighbor, the degree count
is bounded by the maximum in that section. -/
theorem exceptional_parent_count (G : SimpleGraph V) (X Y A : Finset V)
    (k a D : Nat) (hX : X.card=k) (hY : Y.card=k)
    (ha : 1 ≤ a) (hak : a ≤ k) (hA : A ⊆ X) (haA : a ≤ A.card)
    (hneigh : ∀ x ∈ A, k-a+1 ≤ cutDegree G Y x)
    (hforbid : ∀ x ∈ A, ∀ y ∈ Y, D < cutDegree G X y → ¬ G.Adj x y) :
    cutEdges G X Y ≤ max (k*D) ((k-a+1)*D+(a-1)*(k-a)) := by
  classical
  let Z := Y.filter (fun y => D < cutDegree G X y)
  have hz : Z ⊆ Y := Finset.filter_subset _ _
  have hzc := Finset.card_le_card hz
  have hAc := Finset.card_le_card hA
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hnx : neighbors G x ∩ Y ⊆ Y \ Z := by
    intro y hy
    obtain ⟨hyn,hyY⟩ := Finset.mem_inter.mp hy
    refine Finset.mem_sdiff.mpr ⟨hyY,?_⟩
    intro hyZ
    exact hforbid x hx y hyY (Finset.mem_filter.mp hyZ).2 ((mem_neighbors_iff G x y).mp hyn)
  have hg : Z.card ≤ a-1 := by
    have h := Finset.card_le_card hnx
    rw [Finset.card_sdiff_of_subset hz,hY] at h
    have hh := hneigh x hx
    change k-a+1 ≤ (neighbors G x ∩ Y).card at hh
    omega
  have hhigh : cutEdges G X Z ≤ (k-a)*Z.card := by
    apply cutEdges_degree_upper
    intro y hy
    have hsub : neighbors G y ∩ X ⊆ X \ A := by
      intro z hz'
      obtain ⟨hzn,hzX⟩ := Finset.mem_inter.mp hz'
      refine Finset.mem_sdiff.mpr ⟨hzX,?_⟩
      intro hzA
      exact hforbid z hzA y (hz hy) (Finset.mem_filter.mp hy).2
        (G.symm ((mem_neighbors_iff G y z).mp hzn))
    have h := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hA,hX] at h
    change (neighbors G y ∩ X).card ≤ k-a
    omega
  have hlow : cutEdges G X (Y \ Z) ≤ D*(k-Z.card) := by
    have h := cutEdges_degree_upper G X (Y \ Z) D (by
      intro y hy
      obtain ⟨hyY,hyZ⟩ := Finset.mem_sdiff.mp hy
      by_contra hh
      exact hyZ (Finset.mem_filter.mpr ⟨hyY,by omega⟩))
    simpa only [Finset.card_sdiff_of_subset hz,hY] using h
  have hs := cutEdges_split_right G X Y Z hz
  have hb : cutEdges G X Y ≤ (k-a)*Z.card+D*(k-Z.card) := by omega
  have hc : Z.card+(k-Z.card)=k := by omega
  have hd : (a-1)+(k-a+1)=k := by omega
  by_cases h : k-a ≤ D
  · apply le_trans _ (le_max_left _ _)
    have hmul := Nat.mul_le_mul_right Z.card h
    nlinarith only [hb,hmul,show D*(Z.card+(k-Z.card))=D*k by rw [hc]]
  · apply le_trans _ (le_max_right _ _)
    have hdiff : Z.card+(a-1-Z.card)=a-1 := by omega
    have hdiff2 : (k-a+1)+(a-1-Z.card)=k-Z.card := by omega
    have hm := Nat.mul_le_mul_right (a-1-Z.card) (show D ≤ k-a by omega)
    nlinarith only [hb,hm,
      show (k-a)*(Z.card+(a-1-Z.card))=(k-a)*(a-1) by rw [hdiff],
      show D*((k-a+1)+(a-1-Z.card))=D*(k-Z.card) by rw [hdiff2]]


/-- Counting part of Lemma 3.2. The cap hypothesis expresses precisely
what the rooted extension of the missing leaf must establish. Thresholds
of the full tree are p+2 and q+1. -/
theorem one_leaf_count_from_core_cap (G : SimpleGraph V) (X Y : Finset V)
    (k p q : Nat) (hX : X.card=k) (hY : Y.card=k)
    (hp : p+2 ≤ k) (hq : q+1 ≤ k)
    (hfull : ¬ HasBicore G X Y (p+1) q)
    (hcap : ∀ A B : Finset V, A ⊆ X → B ⊆ Y →
      p+1 ≤ A.card → q+1 ≤ B.card →
      (∀ x ∈ A, q+1 ≤ cutDegree G B x) →
      (∀ y ∈ B, p+1 ≤ cutDegree G A y) →
      ∀ y ∈ B, cutDegree G X y ≤ p+1) :
    cutEdges G X Y ≤ min (k*((p+1)+q)-(p+1)*q)
      (max (k*(p+q)-p*q) ((p+1)*k+(k-p-2)*q)) := by
  classical
  have hordinary := balanced_peeling G X Y (p+1) q k hX hY (by omega) (by omega) hfull
  apply le_min (by omega)
  by_cases hsmall : HasBicore G X Y p q
  · obtain ⟨A,B,hA,hB,ha,hb,hl,hr,hbudget,hremoved⟩ :=
      peeling_survivor G X Y p q hsmall
    have ha' := Finset.card_le_card hA
    have hb' := Finset.card_le_card hB
    let u := k-A.card
    let v := k-B.card
    have hu : A.card+u=k := by dsimp [u]; omega
    have hv : B.card+v=k := by dsimp [v]; omega
    have hsurv : cutEdges G A B ≤ (p+1)*B.card := by
      apply cutEdges_degree_upper
      intro y hy
      exact (cutDegree_mono_set G y hA).trans (hcap A B hA hB ha hb hl hr y hy)
    have heq : ∀ y ∈ B, neighbors G y ∩ A = neighbors G y ∩ X := by
      intro y hy
      have hs : neighbors G y ∩ A ⊆ neighbors G y ∩ X := by
        intro z hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,hA (Finset.mem_inter.mp hz).2⟩
      apply Finset.eq_of_subset_of_card_le hs
      have h1 := hr y hy
      have h2 := hcap A B hA hB ha hb hl hr y hy
      change p+1 ≤ (neighbors G y ∩ A).card at h1
      change (neighbors G y ∩ X).card ≤ p+1 at h2
      omega
    have hcross : cutEdges G (X \ A) Y ≤ v*u := by
      rw [cutEdges_symm]
      have h := cutEdges_degree_upper G Y (X \ A) v (by
        intro x hx
        obtain ⟨hxX,hxA⟩ := Finset.mem_sdiff.mp hx
        have hs : neighbors G x ∩ Y ⊆ Y \ B := by
          intro y hy
          obtain ⟨hyn,hyY⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyY,?_⟩
          intro hyB
          have hmem : x ∈ neighbors G y ∩ X :=
            Finset.mem_inter.mpr ⟨(mem_neighbors_iff G y x).mpr
              (G.symm ((mem_neighbors_iff G x y).mp hyn)),hxX⟩
          rw [← heq y hyB] at hmem
          exact hxA (Finset.mem_inter.mp hmem).2
        have hh := Finset.card_le_card hs
        rw [Finset.card_sdiff_of_subset hB,hY] at hh
        exact hh)
      simpa only [Finset.card_sdiff_of_subset hA,hX,u] using h
    have hout : cutEdges G A (Y \ B) ≤ p*v := by
      have h := cutEdges_degree_upper G A (Y \ B) p hremoved
      simpa only [Finset.card_sdiff_of_subset hB,hY,v] using h
    have hsplit : cutEdges G X Y =
        cutEdges G A B+cutEdges G A (Y \ B)+cutEdges G (X \ A) Y := by
      have h := cutEdges_split_right G Y X A hA
      rw [cutEdges_symm G Y X,cutEdges_symm G Y A,cutEdges_symm G Y (X \ A)] at h
      rw [h,cutEdges_split_right G A Y B hB]
    rw [hX,hY] at hbudget
    change cutEdges G X Y ≤ cutEdges G A B+q*u+p*v at hbudget
    have hsum : (p+1)*(B.card+v)=(p+1)*k := by rw [hv]
    have hbound1 : cutEdges G X Y+v ≤ (p+1)*k+q*u := by
      nlinarith only [hbudget,hsurv,hsum]
    have hbound2 : cutEdges G X Y+v ≤ (p+1)*k+v*u := by
      nlinarith only [hsplit,hsurv,hout,hcross,hsum]
    have hsize : u ≤ (k-p-2)+1 := by omega
    have hfinal : cutEdges G X Y ≤ (p+1)*k+(k-p-2)*q := by
      by_cases hqv : q ≤ v
      · have hm := Nat.mul_le_mul_left q hsize
        nlinarith only [hbound1,hm,hqv]
      · have hm := Nat.mul_le_mul_left v hsize
        have hmv := Nat.mul_le_mul_left (k-p-2) (show v ≤ q by omega)
        nlinarith only [hbound2,hm,hmv]
    exact hfinal.trans (le_max_right _ _)
  · have hb := balanced_peeling G X Y p q k hX hY (by omega) (by omega) hsmall
    exact (show cutEdges G X Y ≤ k*(p+q)-p*q by omega).trans (le_max_left _ _)

end
#print axioms one_leaf_count_from_core_cap
#print axioms degree_compatibility
#print axioms peeling_survivor
#print axioms exceptional_parent_count
end Erdos580
