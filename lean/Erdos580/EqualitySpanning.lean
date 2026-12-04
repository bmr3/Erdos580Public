import Erdos580.Extremal548

namespace Erdos580
namespace Equality
open Erdos548
open scoped BigOperators

/-- A-spanning cut in the terminology of Riordan--Scott, Theorem 2:
the head b is adjacent to the last vertex w of the prefix, and the
prefix (not including b) contains a rooted copy of A at w. -/
def SpansAt {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (l : List V) (k : Nat) : Prop :=
  ∃ b q w, l=b::q ∧ (q.take k).getLast?=some w ∧ G.Adj b w ∧
    ∃ f : A.Copy G, f r=w ∧ ∀ x, f x ∈ (q.take k).toFinset

noncomputable def spanCuts {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (l : List V) (n : Nat) : Finset Nat := by
  classical
  exact (Finset.range n).filter (SpansAt A r G l)

noncomputable def spanPairs {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (l₀ : List V) : Finset (List V × Nat) := by
  classical
  exact (permutationWords l₀ ×ˢ Finset.range l₀.length).filter
    (fun p => SpansAt A r G p.1 p.2)

theorem mem_spanPairs {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (l₀ l : List V) (k : Nat) :
    (l,k) ∈ spanPairs A r G l₀ ↔
      l.Perm l₀ ∧ k<l₀.length ∧ SpansAt A r G l k := by
  classical
  simp only [spanPairs,Finset.mem_filter,Finset.mem_product,
    mem_permutationWords,Finset.mem_range,and_assoc]

/-- The prefix-reversal injection. The preceding qualifying cut ensures
that the copy avoids the endpoint that becomes the new head. Reuses the
same involution as the pinned Erdős–Sós proof, with no new axioms. -/
theorem spans_of_earlier_qualifying_cut {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (l : List V) (hl : l.Nodup) (k : Nat) (hk : k<l.length)
    (hs : FullWordQualifies G.Adj (RootedWordFamily A r G) l k)
    (j : Nat) (hjk : j<k)
    (hj : FullWordQualifies G.Adj (RootedWordFamily A r G) l j) :
    SpansAt A r G (reverseWordAt l (k+1)) k := by
  classical
  obtain ⟨b,q,rfl,hm,_⟩ := hs
  have hkq : k ≤ q.length := by simpa only [List.length_cons,Nat.lt_add_one_iff] using hk
  have hj' := (fullWordQualifies_cons G.Adj (RootedWordFamily A r G) b q j).mp hj
  obtain ⟨f,hfr,hspan⟩ := hj'.2
  obtain ⟨w,hw,hbw⟩ := hm
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hw
  let z := q.drop k
  have hq : q=p++w::z := by
    have he := List.take_append_drop k q
    rw [hp] at he
    simpa only [List.append_assoc,List.singleton_append] using he.symm
  have hpk : p.length+1=k := by
    have he := congrArg List.length hp
    simp only [List.length_take,List.length_append,List.length_singleton] at he
    omega
  have hjp : j ≤ p.length := by omega
  have htakej : q.take j=p.take j := by
    rw [hq,List.take_append_of_le_length hjp]
  have hrev : reverseWordAt (b::q) (k+1)=w::(p.reverse++b::z.reverse) := by
    rw [hq,← hpk]
    simpa only [Nat.add_assoc] using reverseWordAt_decomposition b w p z
  have hnewtake : (p.reverse++b::z.reverse).take k=p.reverse++[b] := by
    have he : p.reverse++b::z.reverse=(p.reverse++[b])++z.reverse := by
      simp only [List.append_assoc,List.singleton_append]
    have hlen : (p.reverse++[b]).length=k := by
      simp only [List.length_append,List.length_reverse,List.length_singleton]
      exact hpk
    rw [he,← hlen,List.take_left]
  refine ⟨w,p.reverse++b::z.reverse,b,hrev,?_,hbw.symm,f,hfr,?_⟩
  · rw [hnewtake]
    exact List.getLast?_concat
  · intro x
    rw [hnewtake]
    rcases Finset.mem_insert.mp (hspan x) with hx | hx
    · rw [hx]
      exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _))
    · rw [htakej] at hx
      apply List.mem_toFinset.mpr
      apply List.mem_append_left
      exact List.mem_reverse.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))

/-- The inclusive rooted count exceeds the spanning count by at most one
cut per permutation. This proves the lower expectation bound for the
strict spanning edges using the upstream certified inclusive count. -/
theorem span_count_transfer {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (l₀ : List V) (hl : l₀.Nodup) :
    rootedWordCount A r G l₀ ≤
      (spanPairs A r G l₀).card+(permutationWords l₀).card := by
  classical
  let D := fullGoodWordCuts l₀ G.Adj (RootedWordFamily A r G)
  let M := D.filter (fun p => ∃ j, j<p.2 ∧
    FullWordQualifies G.Adj (RootedWordFamily A r G) p.1 j)
  have hMD : M ⊆ D := Finset.filter_subset _ _
  have hfirst : (D \ M).card ≤ (permutationWords l₀).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have hpD := (Finset.mem_sdiff.mp hp).1
      exact (mem_permutationWords _ _).mpr ((mem_fullGoodWordCuts l₀ G.Adj _ p.1 p.2).mp hpD).1
    · intro p hp q hq he
      have hpD := (mem_fullGoodWordCuts l₀ G.Adj _ p.1 p.2).mp (Finset.mem_sdiff.mp hp).1
      have hqD := (mem_fullGoodWordCuts l₀ G.Adj _ q.1 q.2).mp (Finset.mem_sdiff.mp hq).1
      apply Prod.ext he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · apply (Finset.mem_sdiff.mp hq).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,
          p.2,h,he ▸ hpD.2.2⟩
      · apply (Finset.mem_sdiff.mp hp).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,
          q.2,h,he.symm ▸ hqD.2.2⟩
  have hmove : M.card ≤ (spanPairs A r G l₀).card := by
    apply Finset.card_le_card_of_injOn reverseCutPair
    · rintro ⟨l,k⟩ hp
      obtain ⟨hpD,j,hjk,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpL,hk,hs⟩ := (mem_fullGoodWordCuts l₀ G.Adj _ l k).mp hpD
      exact (mem_spanPairs A r G l₀ _ _).mpr
        ⟨(reverseWordAt_perm l (k+1)).trans hpL,hk,
          spans_of_earlier_qualifying_cut A r G l (hpL.nodup_iff.mpr hl) k
            (by rwa [hpL.length_eq]) hs j hjk hj⟩
    · exact fun _ _ _ _ h => reverseCutPair_injective h
  have he := Finset.card_sdiff_add_card_eq_card hMD
  change D.card ≤ (spanPairs A r G l₀).card+(permutationWords l₀).card
  omega

theorem span_count_eq_sum {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V) (l₀ : List V) :
    (spanPairs A r G l₀).card =
      ∑ l ∈ permutationWords l₀, (spanCuts A r G l l₀.length).card := by
  classical
  let F := fun l : List V =>
    (spanCuts A r G l l₀.length).image (fun k => (l,k))
  have he : spanPairs A r G l₀ = (permutationWords l₀).biUnion F := by
    ext p
    rcases p with ⟨l,k⟩
    rw [mem_spanPairs,Finset.mem_biUnion]
    constructor
    · rintro ⟨hl,hk,hs⟩
      exact ⟨l,(mem_permutationWords _ _).mpr hl,
        Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hs⟩,rfl⟩⟩
    · rintro ⟨q,hq,hp⟩
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
      have hql := congrArg Prod.fst he
      have hjk := congrArg Prod.snd he
      change q = l at hql
      change j = k at hjk
      subst q
      subst j
      obtain ⟨hk,hs⟩ := Finset.mem_filter.mp hj
      exact ⟨(mem_permutationWords _ _).mp hq,Finset.mem_range.mp hk,hs⟩
  have hd : (permutationWords l₀ : Set (List V)).PairwiseDisjoint F := by
    intro l hl q hq hlq
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hp
    obtain ⟨k,_,he'⟩ := Finset.mem_image.mp hp'
    exact hlq (congrArg Prod.fst (he.trans he'.symm))
  rw [he,Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro l hl
  exact Finset.card_image_of_injective _ (fun j k he => congrArg Prod.snd he)

/-- Riordan--Scott's average lower bound in the equality regime,
stated as an integer count over all permutations, with no probability
or real-number assumptions. Here the original tree has |A|+s+1 vertices. -/
theorem span_count_lower_at_equality {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq V] (A : SimpleGraph U) (r : U) (hA : A.IsTree)
    (ha : 2 ≤ Fintype.card U) (G : SimpleGraph V) (s : Nat)
    (hn : 0 < Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(Fintype.card U+s-1)*Fintype.card V)
    (l₀ : List V) (hl : l₀.Nodup) (hall : ∀ v, v ∈ l₀) :
    s*(permutationWords l₀).card ≤ (spanPairs A r G l₀).card := by
  classical
  have hset : l₀.toFinset=Finset.univ := by
    ext b
    simp [hall b]
  have hlen : l₀.length=Fintype.card V := by
    rw [← Finset.card_univ,← hset,List.toFinset_card_of_nodup hl]
  have hne : l₀ ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
    omega
  have hb := rooted_word_tree_bound A r hA ha G l₀ hl hne
  rw [full_word_base_count G l₀ hl hall,heq,permutationWords_card l₀ hl,hlen] at hb
  have hfactor : (Fintype.card V).factorial =
      Fintype.card V*(Fintype.card V-1).factorial := by
    have he := Nat.factorial_succ (Fintype.card V-1)
    simpa only [Nat.sub_add_cancel hn] using he
  have hterm : (Fintype.card V-1).factorial*
      ((Fintype.card U+s-1)*Fintype.card V) =
      (Fintype.card U+s-1)*(Fintype.card V).factorial := by
    rw [hfactor]
    ring
  rw [hterm] at hb
  have hcoeff : Fintype.card U+s-1=Fintype.card U-2+(s+1) := by omega
  rw [hcoeff,Nat.add_mul] at hb
  have htransfer := span_count_transfer A r G l₀ hl
  rw [permutationWords_card l₀ hl,hlen] at htransfer ⊢
  simp only [Nat.add_mul,Nat.one_mul] at hb
  omega

/-- Once the structural upper bound s is established for every ordering
of a T-free host, the lower bound forces equality for each ordering,
not just on average. This is the exact saturation step in Theorem 2. -/
theorem span_saturation {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (l₀ : List V) (s : Nat)
    (hlower : s*(permutationWords l₀).card ≤ (spanPairs A r G l₀).card)
    (hupper : ∀ l ∈ permutationWords l₀, (spanCuts A r G l l₀.length).card ≤ s) :
    ∀ l ∈ permutationWords l₀, (spanCuts A r G l l₀.length).card = s := by
  classical
  intro l hl
  apply le_antisymm (hupper l hl)
  by_contra hn
  have hlt : (spanCuts A r G l l₀.length).card < s := by omega
  have hs : (∑ q ∈ permutationWords l₀, (spanCuts A r G q l₀.length).card) <
      ∑ q ∈ permutationWords l₀, s :=
    Finset.sum_lt_sum hupper ⟨l,hl,hlt⟩
  rw [span_count_eq_sum] at hlower
  have hconst : (∑ q ∈ permutationWords l₀, s) =
      s*(permutationWords l₀).card := by simp [Nat.mul_comm]
  rw [hconst] at hs
  exact (Nat.not_lt_of_ge hlower) hs

#print axioms spans_of_earlier_qualifying_cut
#print axioms span_count_transfer
#print axioms span_count_eq_sum
#print axioms span_count_lower_at_equality
#print axioms span_saturation
end Equality
end Erdos580
