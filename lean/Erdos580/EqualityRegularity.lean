import Erdos580.EqualitySpanning
import Erdos580.EdgeCounts

namespace Erdos580.Equality
open Erdos548
open scoped BigOperators

/-- The terminal branch decomposition of Riordan--Scott: attach the
branch vertex to r, then attach s leaves to that new vertex. -/
def terminalBranch {U : Type*} (A : SimpleGraph U) (r : U) (s : Nat) :
    SimpleGraph ((U ⊕ Fin 1) ⊕ Fin s) :=
  attachLeaves (attachLeaves A r 1) (Sum.inr 0) s

/-- An actual rooted copy of A, a new branch vertex, and s distinct
unused adjacent vertices give a copy of the terminal-branch tree. -/
theorem terminalBranch_contains {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (s : Nat) (f : A.Copy G) (b : V) (N : Finset V)
    (hb : G.Adj b (f r)) (hbfree : b ∉ Set.range f)
    (hN : s ≤ N.card)
    (hneigh : ∀ v ∈ N, G.Adj b v)
    (hfresh : ∀ v ∈ N, v ∉ Set.range f) :
    Contains G (terminalBranch A r s) := by
  classical
  let e := Fintype.equivFin (↥N)
  have hcard : Fintype.card (↥N) = N.card := Fintype.card_coe _
  let g : Fin s → V := fun i => (e.symm (Fin.castLE (hN.trans (le_of_eq hcard.symm)) i)).val
  have hg : ∀ i, g i ∈ N := fun i => (e.symm (Fin.castLE (hN.trans (le_of_eq hcard.symm)) i)).property
  have hgi : Function.Injective g := by
    intro i j he
    exact Fin.castLE_injective _ (e.symm.injective (Subtype.ext he))
  let F : (U ⊕ Fin 1) ⊕ Fin s → V :=
    Sum.elim (Sum.elim f (fun _ => b)) g
  refine ⟨F,?_,?_⟩
  · rintro ((u | u) | u) ((v | v) | v) he
    · exact congrArg (fun x : U => Sum.inl (Sum.inl x)) (f.injective he)
    · exact False.elim (hbfree ⟨u,he⟩)
    · exact False.elim (hfresh (g v) (hg v) ⟨u,he⟩)
    · exact False.elim (hbfree ⟨v,he.symm⟩)
    · exact congrArg (fun x : Fin 1 => Sum.inl (Sum.inr x)) (Subsingleton.elim u v)
    · exact False.elim ((hneigh (g v) (hg v)).ne he)
    · exact False.elim (hfresh (g u) (hg u) ⟨v,he.symm⟩)
    · exact False.elim ((hneigh (g u) (hg u)).ne he.symm)
    · exact congrArg Sum.inr (hgi he)
  · rintro ((u | u) | u) ((v | v) | v) ha
    · exact f.toHom.map_adj ha
    · change u=r at ha
      subst u
      exact G.symm hb
    · change Sum.inl u = Sum.inr (0 : Fin 1) at ha
      cases ha
    · change v=r at ha
      subst v
      exact hb
    · exact False.elim ha
    · exact hneigh _ (hg v)
    · change Sum.inl v = Sum.inr (0 : Fin 1) at ha
      cases ha
    · exact G.symm (hneigh _ (hg u))
    · exact False.elim ha

/-- The endpoint of a spanning cut is the (k-1)-th entry of its tail.
Both the rooted copy and the actual edge are retained. -/
theorem span_endpoint {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V) (b : V)
    (q : List V) (k : Nat) (hk : k≤q.length)
    (hs : SpansAt A r G (b::q) k) :
    0<k ∧ ∃ w, q[k-1]?=some w ∧ G.Adj b w ∧
      ∃ f : A.Copy G, f r=w ∧ ∀ x, f x ∈ (q.take k).toFinset := by
  obtain ⟨b',q',w,he,hw,ha,f,hfr,hf⟩ := hs
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  have hpos : 0<k := by
    by_contra hn
    have hz : k=0 := by omega
    subst k
    simp at hw
  rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left hk,
    List.getElem?_take_of_lt (show k-1<k by omega)] at hw
  exact ⟨hpos,w,hw,ha,f,hfr,hf⟩

/-- A-spanning cuts cannot outnumber s in a terminal-branch-free host.
This is Step 1 of the equality argument, independently of the density
assumption. The first cut supplies A; later cuts supply the s leaves. -/
theorem span_upper_of_terminal_free {U V : Type*} [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V) (s : Nat)
    (l : List V) (hl : l.Nodup)
    (hfree : ¬ Contains G (terminalBranch A r s)) :
    (spanCuts A r G l l.length).card ≤ s := by
  classical
  cases l with
  | nil => simp [spanCuts]
  | cons b q =>
    let K := spanCuts A r G (b::q) (b::q).length
    change K.card ≤ s
    by_contra hn
    have hpos : 0<K.card := by omega
    have hnon : K.Nonempty := Finset.card_pos.mp hpos
    let k := K.min' hnon
    have hkK : k ∈ K := K.min'_mem hnon
    have hget : ∀ j ∈ K, 0<j ∧ j≤q.length ∧
        ∃ w, q[j-1]?=some w ∧ G.Adj b w ∧
          ∃ f : A.Copy G, f r=w ∧ ∀ x, f x ∈ (q.take j).toFinset := by
      intro j hj
      obtain ⟨hjrange,hspan⟩ := Finset.mem_filter.mp hj
      have hjlen : j≤q.length := by
        have h := Finset.mem_range.mp hjrange
        simp only [List.length_cons] at h
        omega
      obtain ⟨hpos',h⟩ := span_endpoint A r G b q j hjlen hspan
      exact ⟨hpos',hjlen,h⟩
    obtain ⟨hkpos,hklen,w,hw,haw,f,hfr,hf⟩ := hget k hkK
    have hbfree : b ∉ Set.range f := by
      rintro ⟨x,hx⟩
      have hm := List.mem_toFinset.mp (hf x)
      rw [hx] at hm
      exact (List.nodup_cons.mp hl).1 (List.mem_of_mem_take hm)
    let ep : Nat → V := fun j => (q[j-1]?).getD b
    let J := K.erase k
    let N := J.image ep
    have hq := (List.nodup_cons.mp hl).2
    have hjfacts : ∀ j ∈ J, k<j ∧ 0<j ∧ j≤q.length ∧
        q[j-1]?=some (ep j) ∧ G.Adj b (ep j) := by
      intro j hj
      obtain ⟨hne,hjK⟩ := Finset.mem_erase.mp hj
      have hle : k≤j := K.min'_le j hjK
      obtain ⟨hjpos,hjlen,z,hz,haz,_⟩ := hget j hjK
      have he : ep j=z := by simp [ep,hz]
      exact ⟨by omega,hjpos,hjlen,by rw [he]; exact hz,by rw [he]; exact haz⟩
    have hNcard : s≤N.card := by
      have he : N.card=J.card := by
        apply Finset.card_image_of_injOn
        intro i hi j hj he
        obtain ⟨_,hip,hil,hie,_⟩ := hjfacts i hi
        obtain ⟨_,hjp,hjl,hje,_⟩ := hjfacts j hj
        by_contra hij
        rcases lt_or_gt_of_ne hij with hh | hh
        · have h := List.nodup_iff_getElem?_ne_getElem?.mp hq (i-1) (j-1)
            (by omega) (by omega)
          exact h (by rw [hie,hje,he])
        · have h := List.nodup_iff_getElem?_ne_getElem?.mp hq (j-1) (i-1)
            (by omega) (by omega)
          exact h (by rw [hie,hje,he])
      rw [he,Finset.card_erase_of_mem hkK]
      omega
    apply hfree (terminalBranch_contains A r G s f b N
      (by rw [hfr]; exact haw) hbfree hNcard ?_ ?_)
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      exact (hjfacts j hj).2.2.2.2
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hjgt,hjp,hjl,hje,_⟩ := hjfacts j hj
      rintro ⟨x,hx⟩
      have hxmem := List.mem_toFinset.mp (hf x)
      rw [hx] at hxmem
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hxmem
      obtain ⟨hil,_⟩ := List.getElem?_eq_some_iff.mp hi
      have hik : i<k := by simp only [List.length_take] at hil; omega
      rw [List.getElem?_take_of_lt hik] at hi
      exact (List.nodup_iff_getElem?_ne_getElem?.mp hq i (j-1)
        (by omega) (by omega)) (hi.trans hje.symm)

/-- Each spanning cut has index at least |A|, since its prefix contains
an injective image of A. -/
theorem span_index_lower {U V : Type*} [Fintype U] [DecidableEq V]
    (A : SimpleGraph U) (r : U) (G : SimpleGraph V) (b : V)
    (q : List V) (j : Nat) (hj : j≤q.length)
    (hs : SpansAt A r G (b::q) j) :
    Fintype.card U≤j := by
  classical
  obtain ⟨_,w,_,_,f,_,hf⟩ := span_endpoint A r G b q j hj hs
  let g : U → ↥(q.take j).toFinset := fun u => ⟨f u,hf u⟩
  have hgi : Function.Injective g := fun u v h => f.injective (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective g hgi
  simp only [Fintype.card_coe] at hc
  exact hc.trans ((List.toFinset_card_le _).trans (by simp [List.length_take]))

/-- For an ordering with all neighbors of b first, every spanning cut
has index at most their number. Thus saturation forces a minimum degree
of |A|+s-1, as in Step 2 of Riordan--Scott. -/
theorem degree_lower_of_saturation {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (A : SimpleGraph U) (r : U) (G : SimpleGraph V)
    (s : Nat) (hs : 0<s) (l₀ : List V) (hl : l₀.Nodup)
    (hall : ∀ v, v ∈ l₀)
    (hsat : ∀ l ∈ permutationWords l₀,
      (spanCuts A r G l l₀.length).card=s) :
    ∀ b : V, Fintype.card U+s-1≤(neighbors G b).card := by
  classical
  intro b
  let p : V → Bool := fun x => decide (G.Adj b x)
  let N := (l₀.erase b).filter p
  let R := (l₀.erase b).filter (fun x => !p x)
  let q := N++R
  have hperm : (b::q).Perm l₀ :=
    List.cons_perm_iff_perm_erase.mpr ⟨hall b,List.filter_append_perm p (l₀.erase b)⟩
  have hq := hperm.length_eq
  let K := spanCuts A r G (b::q) l₀.length
  have hK : K.card=s := hsat _ ((mem_permutationWords _ _).mpr hperm)
  have hN : N.toFinset=neighbors G b := by
    ext x
    simp only [List.mem_toFinset,mem_neighbors_iff,N,List.mem_filter,p,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hx
      exact ⟨(List.mem_erase_of_ne hx.ne.symm).mpr (hall x),hx⟩
  have hlen : N.length=(neighbors G b).card := by
    rw [← hN,List.toFinset_card_of_nodup ((hl.erase b).filter _)]
  have hbound : K ⊆ Finset.Icc (Fintype.card U) N.length := by
    intro j hj
    obtain ⟨hjrange,hspan⟩ := Finset.mem_filter.mp hj
    have hjlen : j≤q.length := by
      have h := Finset.mem_range.mp hjrange
      simp only [List.length_cons] at hq
      omega
    apply Finset.mem_Icc.mpr
    refine ⟨span_index_lower A r G b q j hjlen hspan,?_⟩
    by_contra hn
    obtain ⟨hjpos,w,hw,ha,_⟩ := span_endpoint A r G b q j hjlen hspan
    change (N++R)[j-1]?=some w at hw
    rw [List.getElem?_append_right (show N.length≤j-1 by omega)] at hw
    have hm := List.mem_iff_getElem?.mpr ⟨_,hw⟩
    have hbad := (List.mem_filter.mp hm).2
    simp [p,ha] at hbad
  have hc := Finset.card_le_card hbound
  rw [hK,Nat.card_Icc,hlen] at hc
  omega

/-- Full regularity for the terminal-branch decomposition; no clique
structure or degree bound is assumed. The tree decomposition is supplied
explicitly and can later be certified on each representative. -/
theorem regular_of_terminal_equality {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq V] (A : SimpleGraph U) (r : U) (hA : A.IsTree)
    (ha : 2≤Fintype.card U) (G : SimpleGraph V)
    (s : Nat) (hs : 0<s) (hn : 0<Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(Fintype.card U+s-1)*Fintype.card V)
    (hfree : ¬ Contains G (terminalBranch A r s)) :
    ∀ b : V, (neighbors G b).card=Fintype.card U+s-1 := by
  classical
  let l₀ : List V := Finset.univ.toList
  have hl : l₀.Nodup := Finset.nodup_toList _
  have hall : ∀ v, v ∈ l₀ := by simp [l₀]
  have hlo := span_count_lower_at_equality A r hA ha G s hn heq l₀ hl hall
  have hup : ∀ l ∈ permutationWords l₀,
      (spanCuts A r G l l₀.length).card≤s := by
    intro l hm
    have hp := (mem_permutationWords _ _).mp hm
    rw [← hp.length_eq]
    exact span_upper_of_terminal_free A r G s l (hp.nodup_iff.mpr hl) hfree
  have hsat := span_saturation A r G l₀ s hlo hup
  have hmin := degree_lower_of_saturation A r G s hs l₀ hl hall hsat
  have hsum : (∑ v : V, (neighbors G v).card) =
      (Fintype.card U+s-1)*Fintype.card V := by
    simp only [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    rw [G.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card,
      ← Nat.card_eq_fintype_card]
    change 2*G.edgeSet.ncard=_
    exact heq
  intro b
  apply le_antisymm _ (hmin b)
  by_contra hb
  have hlt : (∑ v : V, (Fintype.card U+s-1)) <
      ∑ v : V, (neighbors G v).card :=
    Finset.sum_lt_sum (fun v _ => hmin v) ⟨b,Finset.mem_univ _,by omega⟩
  rw [hsum] at hlt
  have hconst : (∑ v : V, (Fintype.card U+s-1)) =
      (Fintype.card U+s-1)*Fintype.card V := by simp [Nat.mul_comm]
  rw [hconst] at hlt
  exact (Nat.lt_irrefl _) hlt

#print axioms terminalBranch_contains
#print axioms span_upper_of_terminal_free
#print axioms degree_lower_of_saturation
#print axioms regular_of_terminal_equality
end Erdos580.Equality
