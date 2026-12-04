import Erdos580.PathLikeWitness

namespace Erdos580

/-- Reverse a simple path without changing its vertices. -/
def reverseIndex {n : Nat} (i : Fin n) : Fin n :=
  ⟨n-1-i.val,by have h := i.isLt; omega⟩

theorem reverseIndex_injective (n : Nat) :
    Function.Injective (@reverseIndex n) := by
  intro i j he
  have hh : (reverseIndex i).val = (reverseIndex j).val :=
    congrArg Fin.val he
  change n-1-i.val = n-1-j.val at hh
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem pathSequence_reverse {V : Type*} (G : SimpleGraph V)
    {n : Nat} (z : Fin n → V) (hz : PathSequence G z) :
    PathSequence G (z ∘ reverseIndex) := by
  refine ⟨hz.1.comp (reverseIndex_injective n),?_⟩
  intro i j hij
  apply G.symm
  apply hz.2
  change n-1-j.val+1=n-1-i.val
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Append a vertex while retaining the old path pointwise. This
strengthening of pathSequence_extend allows a second extension at
the opposite end. -/
theorem pathSequence_append_keep {V : Type*} (G : SimpleGraph V)
    {n : Nat} (hn : 0<n) (z : Fin n → V) (hz : PathSequence G z)
    (w : V) (hfresh : ∀ i, z i ≠ w)
    (hadj : G.Adj (z ⟨n-1,by omega⟩) w) :
    ∃ y : Fin (n+1) → V, PathSequence G y ∧
      (∀ i : Fin n, y (Fin.castSucc i)=z i) ∧
      y (Fin.last n)=w := by
  classical
  let y : Fin (n+1) → V := fun i =>
    if h : i.val<n then z ⟨i.val,h⟩ else w
  refine ⟨y,⟨?_,?_⟩,?_,?_⟩
  · intro i j hij
    by_cases hi : i.val<n <;> by_cases hj : j.val<n
    · have h : z ⟨i.val,hi⟩ = z ⟨j.val,hj⟩ := by
        simpa [y,hi,hj] using hij
      exact Fin.ext (congrArg (fun x : Fin n => x.val) (hz.1 h))
    · exact False.elim (hfresh ⟨i.val,hi⟩ (by simpa [y,hi,hj] using hij))
    · exact False.elim (hfresh ⟨j.val,hj⟩ (by simpa [y,hi,hj] using hij.symm))
    · apply Fin.ext
      have hi' := i.isLt
      have hj' := j.isLt
      omega
  · intro i j hij
    have hj' := j.isLt
    have hi : i.val<n := by omega
    by_cases hj : j.val<n
    · simpa [y,hi,hj] using hz.2 ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    · have he : (⟨i.val,hi⟩ : Fin n) = ⟨n-1,by omega⟩ := by
        apply Fin.ext
        change i.val=n-1
        omega
      simpa [y,hi,hj,he] using hadj
  · intro i
    have h : (Fin.castSucc i).val<n := i.isLt
    simp [y,h]
  · have h : ¬ (Fin.last n).val<n := by simp
    simp [y,h]

theorem pathSequence_append_degree_keep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : Nat} (hn : 0<n)
    (z : Fin n → V) (hz : PathSequence G z)
    (hd : n ≤ (neighbors G (z ⟨n-1,by omega⟩)).card) :
    ∃ y : Fin (n+1) → V, PathSequence G y ∧
      ∀ i : Fin n, y (Fin.castSucc i)=z i := by
  classical
  let last : Fin n := ⟨n-1,by omega⟩
  let U := ((Finset.univ : Finset (Fin n)).erase last).image z
  have hU : U.card<n := by
    have hh : U.card ≤ ((Finset.univ : Finset (Fin n)).erase last).card :=
      Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ last),Finset.card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨w,hw,hnot⟩ := free_neighbor (neighbors G (z last)) U (hU.trans_le hd)
  have ha := (mem_neighbors_iff G (z last) w).mp hw
  have hfresh : ∀ i, z i ≠ w := by
    intro i he
    by_cases hi : i=last
    · subst i
      exact ha.ne he
    · exact hnot (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,he⟩)
  obtain ⟨y,hy,hkeep,_⟩ := pathSequence_append_keep G hn z hz w hfresh ha
  exact ⟨y,hy,hkeep⟩

/-- If there is no (t+1)-vertex path, neither end of a t-vertex
path can have degree at least t. -/
theorem maximal_path_low_ends {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : Nat} (ht : 0<t)
    (hmax : ¬ ∃ z : Fin (t+1) → V, PathSequence G z)
    (z : Fin t → V) (hz : PathSequence G z) :
    (neighbors G (z ⟨0,ht⟩)).card<t ∧
      (neighbors G (z ⟨t-1,by omega⟩)).card<t := by
  have hr : (neighbors G (z ⟨t-1,by omega⟩)).card<t := by
    by_contra hn
    exact hmax (pathSequence_extend_of_degree G ht z hz (by omega))
  have hl : (neighbors G (z ⟨0,ht⟩)).card<t := by
    by_contra hn
    let zr := z ∘ reverseIndex
    have he : reverseIndex (⟨t-1,by omega⟩ : Fin t) = ⟨0,ht⟩ := by
      apply Fin.ext
      change t-1-(t-1)=0
      omega
    have hd : t ≤ (neighbors G (zr ⟨t-1,by omega⟩)).card := by
      change t ≤ (neighbors G (z (reverseIndex ⟨t-1,by omega⟩))).card
      rw [he]
      omega
    exact hmax (pathSequence_extend_of_degree G ht zr (pathSequence_reverse G z hz) hd)
  exact ⟨hl,hr⟩

/-- Two endpoints of degree at least t+1 on a t-vertex path permit
two extensions, one at each end. This is the second part of the
maximal-path endpoint obstruction (Bazgan--Li--Wozniak Lemma 6). -/
theorem high_high_path_extend_twice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : Nat} (ht : 0<t)
    (z : Fin t → V) (hz : PathSequence G z)
    (hl : t+1 ≤ (neighbors G (z ⟨0,ht⟩)).card)
    (hr : t ≤ (neighbors G (z ⟨t-1,by omega⟩)).card) :
    ∃ y : Fin (t+2) → V, PathSequence G y := by
  obtain ⟨y,hy,hkeep⟩ := pathSequence_append_degree_keep G ht z hz hr
  let yr := y ∘ reverseIndex
  have he : reverseIndex (⟨t,by omega⟩ : Fin (t+1)) =
      Fin.castSucc (⟨0,ht⟩ : Fin t) := by
    apply Fin.ext
    change t+1-1-t=0
    omega
  have hd : t+1 ≤ (neighbors G (yr ⟨(t+1)-1,by omega⟩)).card := by
    change t+1 ≤ (neighbors G (y (reverseIndex ⟨t,by omega⟩))).card
    rw [he,hkeep]
    exact hl
  exact pathSequence_extend_of_degree G (by omega) yr (pathSequence_reverse G y hy) hd

/-- Count the outside neighbors of a vertex on an injectively
enumerated set. The vertex itself consumes one position but cannot
be its own neighbor. -/
theorem outside_neighbors_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c : Nat} (z : Fin c → V)
    (hz : Function.Injective z) (i : Fin c) (k : Nat)
    (hd : k ≤ (neighbors G (z i)).card) :
    k+1 ≤ ((neighbors G (z i)) \ (Finset.univ.image z)).card+c := by
  classical
  let P := (Finset.univ : Finset (Fin c)).image z
  let N := neighbors G (z i)
  have hc : P.card=c := by
    rw [Finset.card_image_of_injective _ hz,Finset.card_univ,Fintype.card_fin]
  have hi : z i ∈ P := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hn : z i ∉ N := fun h => ((mem_neighbors_iff G (z i) (z i)).mp h).ne rfl
  have hsub : N ∩ P ⊆ P.erase (z i) := by
    intro x hx
    obtain ⟨hxN,hxP⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hxN),hxP⟩
  have hb := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hi,hc] at hb
  have hs : (N \ P).card+(N ∩ P).card=N.card := by
    exact Finset.card_sdiff_add_card_inter N P
  have hci := i.isLt
  change k ≤ N.card at hd
  change k+1 ≤ (N \ P).card+c
  omega

#print axioms pathSequence_reverse
#print axioms pathSequence_append_keep
#print axioms maximal_path_low_ends
#print axioms high_high_path_extend_twice
#print axioms outside_neighbors_lower
end Erdos580
