import Erdos580.LongCycle
import Erdos580.EdgeCounts

namespace Erdos580
open scoped BigOperators

/-- An edge on the original cycle or one of the two endpoint chords. -/
def ChordAllowed {n : Nat} (i j u v : Fin n) : Prop :=
  (u.val+1=v.val ∨ (u.val+1=n ∧ v.val=0)) ∨
  (v.val+1=u.val ∨ (v.val+1=n ∧ u.val=0)) ∨
  (u.val=0 ∧ v=i) ∨ (v.val=0 ∧ u=i) ∨
  (u.val+1=n ∧ v=j) ∨ (v.val+1=n ∧ u=j)

instance chordAllowedDecidable {n : Nat} (i j u v : Fin n) :
    Decidable (ChordAllowed i j u v) := by
  unfold ChordAllowed
  infer_instance

def ChordLayout {n p : Nat} (i j : Fin n) (q : Fin p → Fin n) : Prop :=
  Function.Injective q ∧
  ∀ u v : Fin p, (u.val+1=v.val ∨ (u.val+1=p ∧ v.val=0)) →
    ChordAllowed i j (q u) (q v)

instance chordLayoutDecidable {n p : Nat} (i j : Fin n) (q : Fin p → Fin n) :
    Decidable (ChordLayout i j q) := by
  unfold ChordLayout Function.Injective
  infer_instance

/-- Soundness of the chord construction for arbitrary host graphs. -/
theorem chord_layout_sound {V : Type*} {n p : Nat} (G : SimpleGraph V)
    (hn : 0 < n) (hp : 0 < p) (z : Fin n → V)
    (hz : CycleSequence G hn z) (i j : Fin n)
    (hi : G.Adj (z ⟨0,hn⟩) (z i))
    (hj : G.Adj (z ⟨n-1,by omega⟩) (z j))
    (q : Fin p → Fin n) (hq : ChordLayout i j q) :
    ∃ w : Fin p → V, CycleSequence G hp w := by
  have allowed : ∀ u v : Fin n, ChordAllowed i j u v → G.Adj (z u) (z v) := by
    intro u v h
    rcases h with h | h | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact cycle_adjacency G hn z hz u v h
    · exact G.symm (cycle_adjacency G hn z hz v u h)
    · have he : u = ⟨0,hn⟩ := Fin.ext h
      rw [he]
      exact hi
    · have he : v = ⟨0,hn⟩ := Fin.ext h
      rw [he]
      exact G.symm hi
    · have he : u = ⟨n-1,by omega⟩ := Fin.ext (by change u.val=n-1; omega)
      rw [he]
      exact hj
    · have he : v = ⟨n-1,by omega⟩ := Fin.ext (by change v.val=n-1; omega)
      rw [he]
      exact G.symm hj
  refine ⟨z ∘ q,⟨⟨hz.1.1.comp hq.1,?_⟩,?_⟩⟩
  · intro u v huv
    exact allowed _ _ (hq.2 u v (Or.inl huv))
  · exact allowed _ _ (hq.2 _ _ (Or.inr ⟨by change p-1+1=p; omega,rfl⟩))

/-- Bondy's degree-pair argument. A permutation pairs all potential
neighbors of the endpoints of a Hamilton path. Each pair is either
impossible by looplessness or yields the desired cycle. -/
theorem chord_pair_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    {n p : Nat} (G : SimpleGraph V) (hn : 0 < n) (hp : 0 < p)
    (hcard : Fintype.card V = n) (z : Fin n → V) (hz : CycleSequence G hn z)
    (s : Fin n → Fin n) (hs : Function.Injective s)
    (q : Fin n → Fin p → Fin n)
    (hcheck : ∀ i, i.val = 0 ∨ (s i).val+1=n ∨ ChordLayout i (s i) (q i))
    (hfree : ¬ ∃ w : Fin p → V, CycleSequence G hp w) :
    (neighbors G (z ⟨0,hn⟩)).card + (neighbors G (z ⟨n-1,by omega⟩)).card ≤ n := by
  classical
  let x := z ⟨0,hn⟩
  let y := z ⟨n-1,by omega⟩
  have hzsurj : Function.Surjective z :=
    ((Fintype.bijective_iff_injective_and_card z).mpr
      ⟨hz.1.1,by simp [hcard]⟩).2
  have hssurj : Function.Surjective s :=
    ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hs,rfl⟩).2
  let A := Finset.univ.filter (fun i : Fin n => G.Adj x (z i))
  let B := Finset.univ.filter (fun i : Fin n => G.Adj y (z (s i)))
  have hA : A.image z = neighbors G x := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (mem_neighbors_iff G x _).mpr (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,rfl⟩ := hzsurj v
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(mem_neighbors_iff G x _).mp hv⟩,rfl⟩
  have hB : B.image (z ∘ s) = neighbors G y := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (mem_neighbors_iff G y _).mpr (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,rfl⟩ := hzsurj v
      obtain ⟨j,rfl⟩ := hssurj i
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(mem_neighbors_iff G y _).mp hv⟩,rfl⟩
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have hxi := (Finset.mem_filter.mp ha).2
    have hyi := (Finset.mem_filter.mp hb).2
    rcases hcheck i with h | h | h
    · have he : i = ⟨0,hn⟩ := Fin.ext h
      exact hxi.ne (congrArg z he.symm)
    · have he : s i = ⟨n-1,by omega⟩ := Fin.ext (by change (s i).val=n-1; omega)
      exact hyi.ne (congrArg z he.symm)
    · exact hfree (chord_layout_sound G hn hp z hz i (s i) hxi hyi (q i) h)
  have hh := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj,Finset.card_empty] at hh
  have hc := Finset.card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at hc
  rw [← hA,← hB,Finset.card_image_of_injective _ hz.1.1,
    Finset.card_image_of_injective _ (hz.1.1.comp hs)]
  omega

/-- Sum the adjacent endpoint bounds over a Hamilton cycle.
This is the strict-density form of Bondy's theorem for any checked
chord pairing, without a search over host graphs. -/
theorem dense_hamiltonian_contains_of_chord_rule {V : Type*}
    [Fintype V] [DecidableEq V] {n p : Nat} (G : SimpleGraph V)
    (hn : 0 < n) (hp : 0 < p) (hcard : Fintype.card V = n)
    (z : Fin n → V) (hz : CycleSequence G hn z)
    (s : Fin n → Fin n) (hs : Function.Injective s)
    (q : Fin n → Fin p → Fin n)
    (hcheck : ∀ i, i.val = 0 ∨ (s i).val+1=n ∨ ChordLayout i (s i) (q i))
    (hm : n*n < 4*edgeCount G) :
    ∃ w : Fin p → V, CycleSequence G hp w := by
  classical
  by_contra hfree
  let d : Fin n → Nat := fun i => (neighbors G (z i)).card
  let last : Fin n := ⟨n-1,by omega⟩
  have hshift (i : Fin n) : cycleShift i last = cycleShift last i := by
    apply Fin.ext
    change (if i.val+last.val<n then i.val+last.val else i.val+last.val-n) =
      (if last.val+i.val<n then last.val+i.val else last.val+i.val-n)
    rw [Nat.add_comm i.val last.val]
  have hpair : ∀ i : Fin n, d i + d (cycleShift last i) ≤ n := by
    intro i
    have h := chord_pair_degree_bound G hn hp hcard (z ∘ cycleShift i)
      (cycleSequence_rotate G hn z hz i) s hs q hcheck hfree
    change d (cycleShift i ⟨0,hn⟩) + d (cycleShift i last) ≤ n at h
    rw [cycleShift_zero i hn,hshift i] at h
    exact h
  have hsum : (∑ i : Fin n, (d i + d (cycleShift last i))) ≤ n*n := by
    calc
      _ ≤ ∑ _i : Fin n, n := Finset.sum_le_sum (fun i _ => hpair i)
      _ = _ := by simp
  have hb : Function.Bijective (cycleShift last) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨cycleShift_injective last,rfl⟩
  have he := hb.sum_comp d
  rw [Finset.sum_add_distrib,he] at hsum
  have hzbij : Function.Bijective z :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hz.1.1,by simp [hcard]⟩
  have hzsum := hzbij.sum_comp (fun v => (neighbors G v).card)
  change (∑ i : Fin n, d i) = ∑ v : V, (neighbors G v).card at hzsum
  rw [hzsum] at hsum
  have hhand : (∑ v : V, (neighbors G v).card) = 2*edgeCount G := by
    simp only [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    simpa [edgeCount] using G.sum_degrees_eq_twice_card_edges
  rw [hhand] at hsum
  omega

#print axioms chord_layout_sound
#print axioms chord_pair_degree_bound
#print axioms dense_hamiltonian_contains_of_chord_rule

def chordPair10_9 (i : Fin 10) : Fin 10 :=
  (![0,7,8,1,2,3,4,5,6,9] : Fin 10 → Fin 10) i

def chordPath10_9 (i : Fin 10) : Fin 9 → Fin 10 :=
  (![(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 10),(![0,1,2,3,4,5,6,7,9] : Fin 9 → Fin 10),(![0,2,3,4,5,6,7,8,9] : Fin 9 → Fin 10),(![0,1,9,8,7,6,5,4,3] : Fin 9 → Fin 10),(![0,1,2,9,8,7,6,5,4] : Fin 9 → Fin 10),(![0,1,2,3,9,8,7,6,5] : Fin 9 → Fin 10),(![0,1,2,3,4,9,8,7,6] : Fin 9 → Fin 10),(![0,1,2,3,4,5,9,8,7] : Fin 9 → Fin 10),(![0,1,2,3,4,5,6,9,8] : Fin 9 → Fin 10),(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 10)] :
    Fin 10 → Fin 9 → Fin 10) i

theorem chordPairInjective10_9 : Function.Injective chordPair10_9 := by decide

theorem chordRule10_9 : ∀ i : Fin 10, i.val = 0 ∨ (chordPair10_9 i).val+1=10 ∨
    ChordLayout i (chordPair10_9 i) (chordPath10_9 i) := by native_decide

theorem dense_hamiltonian10_9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 10)
    (z : Fin 10 → V) (hz : CycleSequence G (by decide) z)
    (hm : 100 < 4*edgeCount G) :
    ∃ w : Fin 9 → V, CycleSequence G (by decide) w :=
  dense_hamiltonian_contains_of_chord_rule G (by decide) (by decide) hcard z hz
    chordPair10_9 chordPairInjective10_9 chordPath10_9 chordRule10_9 hm

#print axioms dense_hamiltonian10_9

def chordPair11_9 (i : Fin 11) : Fin 11 :=
  (![0,7,8,9,1,2,3,4,5,6,10] : Fin 11 → Fin 11) i

def chordPath11_9 (i : Fin 11) : Fin 9 → Fin 11 :=
  (![(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 11),(![0,1,2,3,4,5,6,7,10] : Fin 9 → Fin 11),(![0,2,3,4,5,6,7,8,10] : Fin 9 → Fin 11),(![0,3,4,5,6,7,8,9,10] : Fin 9 → Fin 11),(![0,1,10,9,8,7,6,5,4] : Fin 9 → Fin 11),(![0,1,2,10,9,8,7,6,5] : Fin 9 → Fin 11),(![0,1,2,3,10,9,8,7,6] : Fin 9 → Fin 11),(![0,1,2,3,4,10,9,8,7] : Fin 9 → Fin 11),(![0,1,2,3,4,5,10,9,8] : Fin 9 → Fin 11),(![0,1,2,3,4,5,6,10,9] : Fin 9 → Fin 11),(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 11)] :
    Fin 11 → Fin 9 → Fin 11) i

theorem chordPairInjective11_9 : Function.Injective chordPair11_9 := by decide

theorem chordRule11_9 : ∀ i : Fin 11, i.val = 0 ∨ (chordPair11_9 i).val+1=11 ∨
    ChordLayout i (chordPair11_9 i) (chordPath11_9 i) := by native_decide

theorem dense_hamiltonian11_9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 11)
    (z : Fin 11 → V) (hz : CycleSequence G (by decide) z)
    (hm : 121 < 4*edgeCount G) :
    ∃ w : Fin 9 → V, CycleSequence G (by decide) w :=
  dense_hamiltonian_contains_of_chord_rule G (by decide) (by decide) hcard z hz
    chordPair11_9 chordPairInjective11_9 chordPath11_9 chordRule11_9 hm

#print axioms dense_hamiltonian11_9

def chordPair12_9 (i : Fin 12) : Fin 12 :=
  (![0,7,8,9,10,1,2,3,4,5,6,11] : Fin 12 → Fin 12) i

def chordPath12_9 (i : Fin 12) : Fin 9 → Fin 12 :=
  (![(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 12),(![0,1,2,3,4,5,6,7,11] : Fin 9 → Fin 12),(![0,2,3,4,5,6,7,8,11] : Fin 9 → Fin 12),(![0,3,4,5,6,7,8,9,11] : Fin 9 → Fin 12),(![0,4,5,6,7,8,9,10,11] : Fin 9 → Fin 12),(![0,1,11,10,9,8,7,6,5] : Fin 9 → Fin 12),(![0,1,2,11,10,9,8,7,6] : Fin 9 → Fin 12),(![0,1,2,3,11,10,9,8,7] : Fin 9 → Fin 12),(![0,1,2,3,4,11,10,9,8] : Fin 9 → Fin 12),(![0,1,2,3,4,5,11,10,9] : Fin 9 → Fin 12),(![0,1,2,3,4,5,6,11,10] : Fin 9 → Fin 12),(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 12)] :
    Fin 12 → Fin 9 → Fin 12) i

theorem chordPairInjective12_9 : Function.Injective chordPair12_9 := by decide

theorem chordRule12_9 : ∀ i : Fin 12, i.val = 0 ∨ (chordPair12_9 i).val+1=12 ∨
    ChordLayout i (chordPair12_9 i) (chordPath12_9 i) := by native_decide

theorem dense_hamiltonian12_9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 12)
    (z : Fin 12 → V) (hz : CycleSequence G (by decide) z)
    (hm : 144 < 4*edgeCount G) :
    ∃ w : Fin 9 → V, CycleSequence G (by decide) w :=
  dense_hamiltonian_contains_of_chord_rule G (by decide) (by decide) hcard z hz
    chordPair12_9 chordPairInjective12_9 chordPath12_9 chordRule12_9 hm

#print axioms dense_hamiltonian12_9

def chordPair13_9 (i : Fin 13) : Fin 13 :=
  (![0,7,8,9,10,11,1,2,3,4,5,6,12] : Fin 13 → Fin 13) i

def chordPath13_9 (i : Fin 13) : Fin 9 → Fin 13 :=
  (![(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 13),(![0,1,2,3,4,5,6,7,12] : Fin 9 → Fin 13),(![0,2,3,4,5,6,7,8,12] : Fin 9 → Fin 13),(![0,3,4,5,6,7,8,9,12] : Fin 9 → Fin 13),(![0,4,5,6,7,8,9,10,12] : Fin 9 → Fin 13),(![0,5,6,7,8,9,10,11,12] : Fin 9 → Fin 13),(![0,1,12,11,10,9,8,7,6] : Fin 9 → Fin 13),(![0,1,2,12,11,10,9,8,7] : Fin 9 → Fin 13),(![0,1,2,3,12,11,10,9,8] : Fin 9 → Fin 13),(![0,1,2,3,4,12,11,10,9] : Fin 9 → Fin 13),(![0,1,2,3,4,5,12,11,10] : Fin 9 → Fin 13),(![0,1,2,3,4,5,6,12,11] : Fin 9 → Fin 13),(![0,0,0,0,0,0,0,0,0] : Fin 9 → Fin 13)] :
    Fin 13 → Fin 9 → Fin 13) i

theorem chordPairInjective13_9 : Function.Injective chordPair13_9 := by decide

theorem chordRule13_9 : ∀ i : Fin 13, i.val = 0 ∨ (chordPair13_9 i).val+1=13 ∨
    ChordLayout i (chordPair13_9 i) (chordPath13_9 i) := by native_decide

theorem dense_hamiltonian13_9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 13)
    (z : Fin 13 → V) (hz : CycleSequence G (by decide) z)
    (hm : 169 < 4*edgeCount G) :
    ∃ w : Fin 9 → V, CycleSequence G (by decide) w :=
  dense_hamiltonian_contains_of_chord_rule G (by decide) (by decide) hcard z hz
    chordPair13_9 chordPairInjective13_9 chordPath13_9 chordRule13_9 hm

#print axioms dense_hamiltonian13_9

def chordPair11_8 (i : Fin 11) : Fin 11 :=
  (![0,6,7,8,9,1,2,3,4,5,10] : Fin 11 → Fin 11) i

def chordPath11_8 (i : Fin 11) : Fin 8 → Fin 11 :=
  (![(![0,0,0,0,0,0,0,0] : Fin 8 → Fin 11),(![0,1,2,3,4,5,6,10] : Fin 8 → Fin 11),(![0,2,3,4,5,6,7,10] : Fin 8 → Fin 11),(![0,3,4,5,6,7,8,10] : Fin 8 → Fin 11),(![0,4,5,6,7,8,9,10] : Fin 8 → Fin 11),(![0,1,10,9,8,7,6,5] : Fin 8 → Fin 11),(![0,1,2,10,9,8,7,6] : Fin 8 → Fin 11),(![0,1,2,3,10,9,8,7] : Fin 8 → Fin 11),(![0,1,2,3,4,10,9,8] : Fin 8 → Fin 11),(![0,1,2,3,4,5,10,9] : Fin 8 → Fin 11),(![0,0,0,0,0,0,0,0] : Fin 8 → Fin 11)] :
    Fin 11 → Fin 8 → Fin 11) i

theorem chordPairInjective11_8 : Function.Injective chordPair11_8 := by decide

theorem chordRule11_8 : ∀ i : Fin 11, i.val = 0 ∨ (chordPair11_8 i).val+1=11 ∨
    ChordLayout i (chordPair11_8 i) (chordPath11_8 i) := by native_decide

theorem dense_hamiltonian11_8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 11)
    (z : Fin 11 → V) (hz : CycleSequence G (by decide) z)
    (hm : 121 < 4*edgeCount G) :
    ∃ w : Fin 8 → V, CycleSequence G (by decide) w :=
  dense_hamiltonian_contains_of_chord_rule G (by decide) (by decide) hcard z hz
    chordPair11_8 chordPairInjective11_8 chordPath11_8 chordRule11_8 hm

#print axioms dense_hamiltonian11_8

def chordPair12_8 (i : Fin 12) : Fin 12 :=
  (![0,6,7,8,9,10,1,2,3,4,5,11] : Fin 12 → Fin 12) i

def chordPath12_8 (i : Fin 12) : Fin 8 → Fin 12 :=
  (![(![0,0,0,0,0,0,0,0] : Fin 8 → Fin 12),(![0,1,2,3,4,5,6,11] : Fin 8 → Fin 12),(![0,2,3,4,5,6,7,11] : Fin 8 → Fin 12),(![0,3,4,5,6,7,8,11] : Fin 8 → Fin 12),(![0,4,5,6,7,8,9,11] : Fin 8 → Fin 12),(![0,5,6,7,8,9,10,11] : Fin 8 → Fin 12),(![0,1,11,10,9,8,7,6] : Fin 8 → Fin 12),(![0,1,2,11,10,9,8,7] : Fin 8 → Fin 12),(![0,1,2,3,11,10,9,8] : Fin 8 → Fin 12),(![0,1,2,3,4,11,10,9] : Fin 8 → Fin 12),(![0,1,2,3,4,5,11,10] : Fin 8 → Fin 12),(![0,0,0,0,0,0,0,0] : Fin 8 → Fin 12)] :
    Fin 12 → Fin 8 → Fin 12) i

theorem chordPairInjective12_8 : Function.Injective chordPair12_8 := by decide

theorem chordRule12_8 : ∀ i : Fin 12, i.val = 0 ∨ (chordPair12_8 i).val+1=12 ∨
    ChordLayout i (chordPair12_8 i) (chordPath12_8 i) := by native_decide

theorem dense_hamiltonian12_8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 12)
    (z : Fin 12 → V) (hz : CycleSequence G (by decide) z)
    (hm : 144 < 4*edgeCount G) :
    ∃ w : Fin 8 → V, CycleSequence G (by decide) w :=
  dense_hamiltonian_contains_of_chord_rule G (by decide) (by decide) hcard z hz
    chordPair12_8 chordPairInjective12_8 chordPath12_8 chordRule12_8 hm

#print axioms dense_hamiltonian12_8

def chordPair13_8 (i : Fin 13) : Fin 13 :=
  (![0,6,7,8,9,10,11,1,2,3,4,5,12] : Fin 13 → Fin 13) i

def chordPath13_8 (i : Fin 13) : Fin 8 → Fin 13 :=
  (![(![0,0,0,0,0,0,0,0] : Fin 8 → Fin 13),(![0,1,2,3,4,5,6,12] : Fin 8 → Fin 13),(![0,2,3,4,5,6,7,12] : Fin 8 → Fin 13),(![0,3,4,5,6,7,8,12] : Fin 8 → Fin 13),(![0,4,5,6,7,8,9,12] : Fin 8 → Fin 13),(![0,5,6,7,8,9,10,12] : Fin 8 → Fin 13),(![0,6,7,8,9,10,11,12] : Fin 8 → Fin 13),(![0,1,12,11,10,9,8,7] : Fin 8 → Fin 13),(![0,1,2,12,11,10,9,8] : Fin 8 → Fin 13),(![0,1,2,3,12,11,10,9] : Fin 8 → Fin 13),(![0,1,2,3,4,12,11,10] : Fin 8 → Fin 13),(![0,1,2,3,4,5,12,11] : Fin 8 → Fin 13),(![0,0,0,0,0,0,0,0] : Fin 8 → Fin 13)] :
    Fin 13 → Fin 8 → Fin 13) i

theorem chordPairInjective13_8 : Function.Injective chordPair13_8 := by decide

theorem chordRule13_8 : ∀ i : Fin 13, i.val = 0 ∨ (chordPair13_8 i).val+1=13 ∨
    ChordLayout i (chordPair13_8 i) (chordPath13_8 i) := by native_decide

theorem dense_hamiltonian13_8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 13)
    (z : Fin 13 → V) (hz : CycleSequence G (by decide) z)
    (hm : 169 < 4*edgeCount G) :
    ∃ w : Fin 8 → V, CycleSequence G (by decide) w :=
  dense_hamiltonian_contains_of_chord_rule G (by decide) (by decide) hcard z hz
    chordPair13_8 chordPairInjective13_8 chordPath13_8 chordRule13_8 hm

#print axioms dense_hamiltonian13_8

end Erdos580
