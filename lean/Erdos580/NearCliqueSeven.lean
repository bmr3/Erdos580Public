import Erdos580.LongPathFinish
import Erdos580.EdgeCounts

namespace Erdos580

/-- Relabel the two fixed endpoints 0 and 6 to any distinct endpoints. -/
def sevenEndpoints (a b : Fin 7) : Fin 7 ≃ Fin 7 :=
  (Equiv.swap 0 a).trans (Equiv.swap ((Equiv.swap 0 a) 6) b)

def sevenAlternate (i : Fin 7) : Fin 7 :=
  (![0,2,4,1,5,3,6] : Fin 7 → Fin 7) i

theorem sevenEndpoints_correct :
    ∀ a b : Fin 7, a ≠ b →
      sevenEndpoints a b 0 = a ∧ sevenEndpoints a b 6 = b := by
  decide

theorem sevenAlternate_injective : Function.Injective sevenAlternate := by
  decide

/-- The paths 0-1-2-3-4-5-6 and 0-2-4-1-5-3-6
have no unordered edge in common. This check is only of two fixed
seven-term sequences, not of any family of host graphs. -/
theorem sevenPaths_disjoint :
    ∀ i j u v : Fin 7, i.val+1=j.val → u.val+1=v.val →
      ¬ ((i=sevenAlternate u ∧ j=sevenAlternate v) ∨
        (i=sevenAlternate v ∧ j=sevenAlternate u)) := by
  decide

/-- In a seven-vertex graph with twenty edges, two distinct missing
unordered pairs are impossible. -/
theorem near_clique_missing_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V = 7)
    (hm : 20 ≤ edgeCount G) (a b x y : V)
    (hab : a ≠ b) (hxy : x ≠ y)
    (hna : ¬ G.Adj a b) (hnx : ¬ G.Adj x y) :
    s(a,b) = s(x,y) := by
  classical
  let D := (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset
  have hs : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  have hc : ((⊤ : SimpleGraph V).edgeFinset).card = 21 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,hn]
    decide
  have hd : D.card ≤ 1 := by
    change ((⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset).card ≤ 1
    rw [Finset.card_sdiff_of_subset hs,hc]
    change 20 ≤ G.edgeFinset.card at hm
    omega
  have h1 : s(a,b) ∈ D := by
    apply Finset.mem_sdiff.mpr
    constructor
    · simpa using hab
    · simpa using hna
  have h2 : s(x,y) ∈ D := by
    apply Finset.mem_sdiff.mpr
    constructor
    · simpa using hxy
    · simpa using hnx
  by_contra h
  have hsub : ({s(a,b),s(x,y)} : Finset (Sym2 V)) ⊆ D := by
    intro v hv
    rcases Finset.mem_insert.mp hv with he | he
    · rwa [he]
    · have he' := Finset.mem_singleton.mp he
      rwa [he']
  have hcard : ({s(a,b),s(x,y)} : Finset (Sym2 V)).card = 2 := by simp [h]
  have hh := Finset.card_le_card hsub
  omega

/-- K7 minus at most one edge is Hamilton-connected. Use two explicit
edge-disjoint Hamiltonian paths for every pair of endpoints. -/
theorem near_clique7_hamilton_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V = 7) (hm : 20 ≤ edgeCount G)
    (x y : V) (hxy : x ≠ y) :
    ∃ p : Fin 7 → V, PathSequence G p ∧ p 0 = x ∧ p 6 = y := by
  classical
  let e : Fin 7 ≃ V := (Fintype.equivFinOfCardEq hn).symm
  let a := e.symm x
  let b := e.symm y
  have hab : a ≠ b := fun h => hxy (e.symm.injective h)
  let f : Fin 7 ≃ V := (sevenEndpoints a b).trans e
  have h0 : f 0 = x := by
    change e (sevenEndpoints a b 0) = x
    rw [(sevenEndpoints_correct a b hab).1]
    exact e.apply_symm_apply x
  have h6 : f 6 = y := by
    change e (sevenEndpoints a b 6) = y
    rw [(sevenEndpoints_correct a b hab).2]
    exact e.apply_symm_apply y
  by_cases hp : ∀ i j : Fin 7, i.val+1=j.val → G.Adj (f i) (f j)
  · exact ⟨f,⟨f.injective,hp⟩,h0,h6⟩
  · push_neg at hp
    obtain ⟨i,j,hij,hnij⟩ := hp
    have hq : ∀ u v : Fin 7, u.val+1=v.val →
        G.Adj (f (sevenAlternate u)) (f (sevenAlternate v)) := by
      intro u v huv
      by_contra h
      have hi : i ≠ j := by
        intro he
        rw [he] at hij
        omega
      have hu : u ≠ v := by
        intro he
        rw [he] at huv
        omega
      have he := near_clique_missing_unique G hn hm
        (f i) (f j) (f (sevenAlternate u)) (f (sevenAlternate v))
        (fun h => hi (f.injective h))
        (fun h => hu (sevenAlternate_injective (f.injective h))) hnij h
      rcases Sym2.eq_iff.mp he with he | he
      · exact sevenPaths_disjoint i j u v hij huv
          (Or.inl ⟨f.injective he.1,f.injective he.2⟩)
      · exact sevenPaths_disjoint i j u v hij huv
          (Or.inr ⟨f.injective he.1,f.injective he.2⟩)
    refine ⟨f ∘ sevenAlternate,⟨f.injective.comp sevenAlternate_injective,hq⟩,?_,?_⟩
    · change f (sevenAlternate 0) = x
      exact h0
    · change f (sevenAlternate 6) = y
      exact h6

/-- Two distinct neighbors in a seven-vertex near-clique force an
eight-cycle. This is the final local obstruction in the dense C7 case. -/
theorem cycle8_of_near_clique_and_exterior {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (hc : C.card = 7)
    (hm : 20 ≤ edgeCount (G.induce (C : Set V)))
    (w : V) (hw : w ∉ C) (ha : 2 ≤ cutDegree G C w) :
    ∃ p : Fin 8 → V, CycleSequence G (by decide) p := by
  classical
  let A := neighbors G w ∩ C
  have hA : 2 ≤ A.card := ha
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hE : 0 < (A.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hE
  obtain ⟨hyx,hyA⟩ := Finset.mem_erase.mp hy
  obtain ⟨hxn,hxC⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyn,hyC⟩ := Finset.mem_inter.mp hyA
  let K := G.induce (C : Set V)
  have hn : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hc
  obtain ⟨p,hp,hp0,hp6⟩ := near_clique7_hamilton_connected K hn hm
    ⟨x,hxC⟩ ⟨y,hyC⟩ (fun h => hyx (congrArg Subtype.val h).symm)
  let q : Fin 7 → V := fun i => (p i).val
  have hq : PathSequence G q := by
    refine ⟨fun i j h => hp.1 (Subtype.ext h),?_⟩
    intro i j hij
    exact hp.2 i j hij
  have hq0 : q 0 = x := congrArg Subtype.val hp0
  have hq6 : q 6 = y := congrArg Subtype.val hp6
  apply common_end_neighbor_cycle G (by decide : 0 < 7) q hq w
  · intro i he
    exact hw (he ▸ (p i).property)
  · rw [show (⟨0,by decide⟩ : Fin 7) = 0 from rfl,hq0]
    exact G.symm ((mem_neighbors_iff G w x).mp hxn)
  · rw [show (⟨7-1,by decide⟩ : Fin 7) = 6 from rfl,hq6]
    exact G.symm ((mem_neighbors_iff G w y).mp hyn)

#print axioms near_clique_missing_unique
#print axioms near_clique7_hamilton_connected
#print axioms cycle8_of_near_clique_and_exterior
end Erdos580
