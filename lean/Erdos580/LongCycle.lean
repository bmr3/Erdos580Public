import Erdos580.LongPath

namespace Erdos580

/-- Cyclic order, including the edge from the last to the first index. -/
def CycleSequence {V : Type*} (G : SimpleGraph V) {c : Nat}
    (hc : 0 < c) (z : Fin c → V) : Prop :=
  PathSequence G z ∧ G.Adj (z ⟨c-1,by omega⟩) (z ⟨0,hc⟩)

/-- Shift the start of the cyclic enumeration by an arbitrary index.
The piecewise formula avoids reduction of variable modulus in omega. -/
def cycleShift {c : Nat} (a i : Fin c) : Fin c :=
  ⟨if a.val+i.val<c then a.val+i.val else a.val+i.val-c,by
    have ha := a.isLt
    have hi := i.isLt
    split <;> omega⟩

theorem cycleShift_injective {c : Nat} (a : Fin c) :
    Function.Injective (cycleShift a) := by
  intro i j h
  have he := congrArg (fun x : Fin c => x.val) h
  change (if a.val+i.val<c then a.val+i.val else a.val+i.val-c) =
    (if a.val+j.val<c then a.val+j.val else a.val+j.val-c) at he
  have ha := a.isLt
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at he <;> split at he <;> omega

theorem cycleShift_zero {c : Nat} (a : Fin c) (hc : 0<c) :
    cycleShift a ⟨0,hc⟩ = a := by
  apply Fin.ext
  change (if a.val+0<c then a.val+0 else a.val+0-c)=a.val
  have ha := a.isLt
  simp [ha]

theorem cycle_adjacency {V : Type*} (G : SimpleGraph V) {c : Nat}
    (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (i j : Fin c) (h : i.val+1=j.val ∨ (i.val+1=c ∧ j.val=0)) :
    G.Adj (z i) (z j) := by
  rcases h with h | ⟨hi,hj⟩
  · exact hz.1.2 i j h
  · have he : i = (⟨c-1,by omega⟩ : Fin c) := by
      apply Fin.ext
      change i.val = c-1
      omega
    have hf : j = (⟨0,hc⟩ : Fin c) := Fin.ext hj
    rw [he,hf]
    exact hz.2

theorem cycleShift_step {c : Nat} (a i j : Fin c)
    (h : i.val+1=j.val ∨ (i.val+1=c ∧ j.val=0)) :
    (cycleShift a i).val+1=(cycleShift a j).val ∨
      ((cycleShift a i).val+1=c ∧ (cycleShift a j).val=0) := by
  have ha := a.isLt
  have hi := i.isLt
  have hj := j.isLt
  change (if a.val+i.val<c then a.val+i.val else a.val+i.val-c)+1 =
      (if a.val+j.val<c then a.val+j.val else a.val+j.val-c) ∨
    ((if a.val+i.val<c then a.val+i.val else a.val+i.val-c)+1=c ∧
      (if a.val+j.val<c then a.val+j.val else a.val+j.val-c)=0)
  by_cases hi' : a.val+i.val<c <;> by_cases hj' : a.val+j.val<c <;>
    simp only [hi',hj',if_true,if_false] <;> omega

theorem cycleSequence_rotate {V : Type*} (G : SimpleGraph V) {c : Nat}
    (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (a : Fin c) : CycleSequence G hc (z ∘ cycleShift a) := by
  refine ⟨⟨hz.1.1.comp (cycleShift_injective a),?_⟩,?_⟩
  · intro i j hij
    exact cycle_adjacency G hc z hz _ _ (cycleShift_step a i j (Or.inl hij))
  · exact cycle_adjacency G hc z hz _ _
      (cycleShift_step a ⟨c-1,by omega⟩ ⟨0,hc⟩ (Or.inr ⟨by change c-1+1=c; omega,rfl⟩))

/-- An outside neighbor of any cycle vertex gives a path containing
all cycle vertices, followed by that neighbor. -/
theorem cycle_append_outside {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (a : Fin c) (w : V) (hf : ∀ i, z i ≠ w) (ha : G.Adj (z a) w) :
    ∃ y : Fin (c+1) → V, PathSequence G y ∧ y (Fin.last c)=w ∧
      (∀ i, y i ≠ w → ∃ j, y i=z j) := by
  let q := (z ∘ cycleShift a) ∘ reverseIndex
  have hq : PathSequence G q :=
    pathSequence_reverse G _ (cycleSequence_rotate G hc z hz a).1
  have he : q ⟨c-1,by omega⟩ = z a := by
    have h0 : reverseIndex (⟨c-1,by omega⟩ : Fin c) = ⟨0,hc⟩ := by
      apply Fin.ext
      change c-1-(c-1)=0
      omega
    change z (cycleShift a (reverseIndex ⟨c-1,by omega⟩))=z a
    rw [h0,cycleShift_zero a hc]
  obtain ⟨y,hy,hkeep,hlast⟩ := pathSequence_append_keep G hc q hq w
    (fun i => hf (cycleShift a (reverseIndex i))) (by rwa [he])
  refine ⟨y,hy,hlast,?_⟩
  intro i hi
  by_cases h : i.val<c
  · let j : Fin c := ⟨i.val,h⟩
    have hj : i=Fin.castSucc j := Fin.ext rfl
    rw [hj,hkeep]
    exact ⟨cycleShift a (reverseIndex j),rfl⟩
  · have hj : i=Fin.last c := by
      apply Fin.ext
      have hh := i.isLt
      change i.val=c
      omega
    exact False.elim (hi (hj ▸ hlast))

/-- Add an exterior two-edge chain, keeping the final endpoint.
Used to exclude long cycles even when a high vertex has no direct
neighbor on the cycle. -/
theorem cycle_append_two_outside {V : Type*} (G : SimpleGraph V)
    {c : Nat} (hc : 0<c) (z : Fin c → V) (hz : CycleSequence G hc z)
    (a : Fin c) (u v : V) (hu : ∀ i, z i ≠ u) (hv : ∀ i, z i ≠ v)
    (huv : u≠v) (ha : G.Adj (z a) u) (hab : G.Adj u v) :
    ∃ y : Fin (c+2) → V, PathSequence G y ∧ y (Fin.last (c+1))=v := by
  obtain ⟨y,hy,hlast,hrange⟩ := cycle_append_outside G hc z hz a u hu ha
  have hf : ∀ i, y i ≠ v := by
    intro i he
    by_cases h : y i=u
    · exact huv (h.symm.trans he)
    · obtain ⟨j,hj⟩ := hrange i h
      exact hv j (hj.symm.trans he)
  have hed : G.Adj (y ⟨c+1-1,by omega⟩) v := by
    have hidx : (⟨c+1-1,by omega⟩ : Fin (c+1))=Fin.last c := by
      apply Fin.ext
      change c+1-1=c
      omega
    rw [hidx,hlast]
    exact hab
  obtain ⟨p,hp,_,hl⟩ := pathSequence_append_keep G (by omega) y hy v hf hed
  exact ⟨p,hp,hl⟩

/-- Two high vertices of a normalized host either are adjacent or
have a common neighbor. Unlike general minimum-counterexample
arguments, this follows immediately from the order 2k. -/
theorem high_adj_or_common {k : Nat} (G : SimpleGraph (Fin (2*k)))
    (u v : Fin (2*k)) (hu : u ∈ high G k) (hv : v ∈ high G k)
    (hne : u≠v) :
    G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj v w := by
  classical
  by_cases h : G.Adj u v
  · exact Or.inl h
  · right
    let A := neighbors G u
    let B := neighbors G v
    let S := (Finset.univ.erase u).erase v
    have hA : A ⊆ S := by
      intro w hw
      have ha := (mem_neighbors_iff G u w).mp hw
      apply Finset.mem_erase.mpr
      refine ⟨fun he => h (by simpa only [he] using ha),Finset.mem_erase.mpr ⟨ha.ne.symm,Finset.mem_univ _⟩⟩
    have hB : B ⊆ S := by
      intro w hw
      have ha := (mem_neighbors_iff G v w).mp hw
      apply Finset.mem_erase.mpr
      refine ⟨ha.ne.symm,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
      intro he
      exact h (G.symm (by simpa only [he] using ha))
    have hcard : S.card < A.card+B.card := by
      have hv' : v ∈ (Finset.univ : Finset (Fin (2*k))).erase u :=
        Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
      dsimp [S]
      rw [Finset.card_erase_of_mem hv',Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ,Fintype.card_fin]
      have h1 : k ≤ A.card := (mem_high_iff G k u).mp hu
      have h2 : k ≤ B.card := (mem_high_iff G k v).mp hv
      have hp : 0 < 2*k := by have hh := u.isLt; omega
      omega
    obtain ⟨w,hwA,hwB⟩ := common_neighbor A B S hA hB hcard
    exact ⟨w,(mem_neighbors_iff G u w).mp hwA,(mem_neighbors_iff G v w).mp hwB⟩

/-- A cycle of t vertices containing a high vertex contradicts maximal
path order t when the high degree threshold is at least t. -/
theorem no_maximal_cycle_with_high {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : Nat} (ht : 0<t)
    (hmax : ¬ ∃ p : Fin (t+1) → V, PathSequence G p)
    (z : Fin t → V) (hz : CycleSequence G ht z)
    (a : Fin t) (hd : t ≤ (neighbors G (z a)).card) : False := by
  classical
  let q := (z ∘ cycleShift a) ∘ reverseIndex
  have hq := pathSequence_reverse G _ (cycleSequence_rotate G ht z hz a).1
  have he : q ⟨t-1,by omega⟩=z a := by
    have h0 : reverseIndex (⟨t-1,by omega⟩ : Fin t)=⟨0,ht⟩ := by
      apply Fin.ext
      change t-1-(t-1)=0
      omega
    change z (cycleShift a (reverseIndex ⟨t-1,by omega⟩))=z a
    rw [h0,cycleShift_zero a ht]
  exact hmax (pathSequence_extend_of_degree G ht q hq (by rwa [he]))

#print axioms cycleSequence_rotate
#print axioms cycle_append_outside
#print axioms cycle_append_two_outside
#print axioms high_adj_or_common
#print axioms no_maximal_cycle_with_high

/-- A cycle shorter than the high set omits at least one high vertex. -/
theorem high_outside_cycle {k c : Nat} (G : SimpleGraph (Fin (2*k)))
    (hL : (high G k).card=k) (z : Fin c → Fin (2*k)) (hc : c<k) :
    ∃ b ∈ high G k, ∀ i, z i≠b := by
  classical
  let P := (Finset.univ : Finset (Fin c)).image z
  have hP : P.card≤c := by
    have h : P.card≤(Finset.univ : Finset (Fin c)).card := Finset.card_image_le
    simpa only [Finset.card_univ,Fintype.card_fin] using h
  obtain ⟨b,hb,hnot⟩ := free_neighbor (high G k) P (by omega)
  refine ⟨b,hb,?_⟩
  intro i he
  exact hnot (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)

/-- An edge in a cycle has at least one high endpoint because the
low vertices are independent. -/
theorem cycle_has_high {k c : Nat} (G : SimpleGraph (Fin (2*k)))
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hc : 0<c) (z : Fin c → Fin (2*k)) (hz : CycleSequence G hc z) :
    ∃ a : Fin c, z a ∈ high G k := by
  classical
  by_cases h : z ⟨0,hc⟩ ∈ high G k
  · exact ⟨⟨0,hc⟩,h⟩
  · refine ⟨⟨c-1,by omega⟩,?_⟩
    by_contra h'
    exact hind _ _ h' h hz.2

/-- A t-vertex path ending at a high vertex is impossible when t≤k
and no path with t+1 vertices exists. -/
theorem no_high_end_of_maximal_order {k t : Nat}
    (G : SimpleGraph (Fin (2*k))) (ht : 0<t) (htk : t≤k)
    (hmax : ¬ ∃ p : Fin (t+1) → Fin (2*k), PathSequence G p)
    (p : Fin t → Fin (2*k)) (hp : PathSequence G p)
    (hhigh : p ⟨t-1,by omega⟩ ∈ high G k) : False := by
  exact hmax (pathSequence_extend_of_degree G ht p hp
    (htk.trans ((mem_high_iff G k _).mp hhigh)))

/-- A cycle of order c=t-1 is impossible. A high vertex outside
the cycle either has a neighbor on it or has a common neighbor
with a high vertex of the cycle. The two cases give a path of
order t ending high or a path of order t+1. -/
theorem no_cycle_one_short {k c : Nat}
    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hc : 0<c) (hck : c+1≤k)
    (hmax : ¬ ∃ p : Fin (c+2) → Fin (2*k), PathSequence G p)
    (z : Fin c → Fin (2*k)) (hz : CycleSequence G hc z) : False := by
  classical
  obtain ⟨b,hb,hout⟩ := high_outside_cycle G hL z (by omega)
  have hno : ∀ a : Fin c, ¬ G.Adj (z a) b := by
    intro a ha
    obtain ⟨p,hp,hlast,_⟩ := cycle_append_outside G hc z hz a b hout ha
    apply no_high_end_of_maximal_order G (t:=c+1) (by omega) hck hmax p hp
    have he : (⟨c+1-1,by omega⟩ : Fin (c+1))=Fin.last c := by
      apply Fin.ext
      change c+1-1=c
      omega
    rw [he,hlast]
    exact hb
  obtain ⟨a,ha⟩ := cycle_has_high G hind hc z hz
  rcases high_adj_or_common G (z a) b ha hb (hout a) with hh | ⟨w,hw1,hw2⟩
  · exact hno a hh
  · have hw : ∀ i, z i≠w := by
      intro i he
      apply hno i
      rw [he]
      exact G.symm hw2
    obtain ⟨p,hp,_⟩ := cycle_append_two_outside G hc z hz a w b hw hout
      hw2.ne.symm hw1 (G.symm hw2)
    exact hmax ⟨p,hp⟩

/-- If c=t-2, every high vertex outside a cycle has a direct
neighbor on it. Otherwise the common-neighbor argument produces
a maximal path ending at a high vertex. -/
theorem outside_high_touches_cycle_two_short {k c : Nat}
    (G : SimpleGraph (Fin (2*k)))
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hc : 0<c) (hck : c+2≤k)
    (hmax : ¬ ∃ p : Fin (c+3) → Fin (2*k), PathSequence G p)
    (z : Fin c → Fin (2*k)) (hz : CycleSequence G hc z)
    (b : Fin (2*k)) (hb : b ∈ high G k) (hout : ∀ i, z i≠b) :
    ∃ a, G.Adj (z a) b := by
  classical
  by_contra hno
  obtain ⟨a,ha⟩ := cycle_has_high G hind hc z hz
  rcases high_adj_or_common G (z a) b ha hb (hout a) with hh | ⟨w,hw1,hw2⟩
  · exact hno ⟨a,hh⟩
  · have hw : ∀ i, z i≠w := by
      intro i he
      apply hno
      refine ⟨i,?_⟩
      rw [he]
      exact G.symm hw2
    obtain ⟨p,hp,hlast⟩ := cycle_append_two_outside G hc z hz a w b hw hout
      hw2.ne.symm hw1 (G.symm hw2)
    apply no_high_end_of_maximal_order G (t:=c+2) (by omega) hck hmax p hp
    have he : (⟨c+2-1,by omega⟩ : Fin (c+2))=Fin.last (c+1) := by
      apply Fin.ext
      change c+2-1=c+1
      omega
    rw [he,hlast]
    exact hb

/-- Two high vertices outside a cycle of order t-2 cannot be adjacent.
Use the direct neighbor of the first to extend the cycle by two. -/
theorem outside_high_independent_two_short {k c : Nat}
    (G : SimpleGraph (Fin (2*k)))
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hc : 0<c) (hck : c+2≤k)
    (hmax : ¬ ∃ p : Fin (c+3) → Fin (2*k), PathSequence G p)
    (z : Fin c → Fin (2*k)) (hz : CycleSequence G hc z)
    (b d : Fin (2*k)) (hb : b ∈ high G k) (hd : d ∈ high G k)
    (houtb : ∀ i, z i≠b) (houtd : ∀ i, z i≠d) : ¬ G.Adj b d := by
  intro hadj
  obtain ⟨a,ha⟩ := outside_high_touches_cycle_two_short G hind hc hck hmax z hz b hb houtb
  obtain ⟨p,hp,hlast⟩ := cycle_append_two_outside G hc z hz a b d houtb houtd
    hadj.ne ha hadj
  apply no_high_end_of_maximal_order G (t:=c+2) (by omega) hck hmax p hp
  have he : (⟨c+2-1,by omega⟩ : Fin (c+2))=Fin.last (c+1) := by
    apply Fin.ext
    change c+2-1=c+1
    omega
  rw [he,hlast]
  exact hd

#print axioms high_outside_cycle
#print axioms no_cycle_one_short
#print axioms outside_high_touches_cycle_two_short
#print axioms outside_high_independent_two_short

end Erdos580
