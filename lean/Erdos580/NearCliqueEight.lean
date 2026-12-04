import Erdos580.NearCliqueSeven

namespace Erdos580

def eightEndpoints (a b : Fin 8) : Fin 8 ≃ Fin 8 :=
  (Equiv.swap 0 a).trans (Equiv.swap ((Equiv.swap 0 a) 7) b)

theorem eightEndpoints_correct :
    ∀ a b : Fin 8, a ≠ b → eightEndpoints a b 0 = a ∧ eightEndpoints a b 7 = b := by decide

def eightPaths (a : Fin 3) : Fin 8 → Fin 8 :=
  (![(![0,1,2,3,4,5,6,7] : Fin 8 → Fin 8),
      ![0,2,4,1,6,3,5,7], ![0,3,1,5,2,6,4,7]] : Fin 3 → Fin 8 → Fin 8) a

theorem eightPaths_injective : ∀ a : Fin 3, Function.Injective (eightPaths a) := by decide

theorem eightPaths_endpoints : ∀ a : Fin 3, eightPaths a 0=0 ∧ eightPaths a 7=7 := by decide

theorem eightPaths_disjoint :
    ∀ a b : Fin 3, a ≠ b → ∀ i j u v : Fin 8, i.val+1=j.val → u.val+1=v.val →
      ¬ ((eightPaths a i=eightPaths b u ∧ eightPaths a j=eightPaths b v) ∨
        (eightPaths a i=eightPaths b v ∧ eightPaths a j=eightPaths b u)) := by native_decide

/-- Three edge-disjoint Hamilton paths with prescribed endpoints
survive any two missing edges. -/
theorem near_clique8_hamilton_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V=8) (hm : 26≤edgeCount G)
    (x y : V) (hxy : x≠y) :
    ∃ p : Fin 8 → V, PathSequence G p ∧ p 0=x ∧ p 7=y := by
  classical
  let e : Fin 8 ≃ V := (Fintype.equivFinOfCardEq hn).symm
  let a := e.symm x
  let b := e.symm y
  have hab : a≠b := fun h => hxy (e.symm.injective h)
  let f : Fin 8 ≃ V := (eightEndpoints a b).trans e
  have h0 : f 0=x := by
    change e (eightEndpoints a b 0)=x
    rw [(eightEndpoints_correct a b hab).1]
    exact e.apply_symm_apply x
  have h7 : f 7=y := by
    change e (eightEndpoints a b 7)=y
    rw [(eightEndpoints_correct a b hab).2]
    exact e.apply_symm_apply y
  by_contra hfree
  have hmissing (l : Fin 3) : ∃ i j : Fin 8, i.val+1=j.val ∧ ¬ G.Adj (f (eightPaths l i)) (f (eightPaths l j)) := by
    by_contra h
    push_neg at h
    apply hfree
    refine ⟨f ∘ eightPaths l,⟨f.injective.comp (eightPaths_injective l),h⟩,?_,?_⟩
    · change f (eightPaths l 0)=x
      rw [(eightPaths_endpoints l).1,h0]
    · change f (eightPaths l 7)=y
      rw [(eightPaths_endpoints l).2,h7]
  choose i j hij hmiss using hmissing
  let D := (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset
  have hs : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := SimpleGraph.edgeFinset_mono le_top
  have hc : ((⊤ : SimpleGraph V).edgeFinset).card=28 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,hn]
    decide
  have hd : D.card≤2 := by
    change ((⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset).card≤2
    rw [Finset.card_sdiff_of_subset hs,hc]
    change 26≤G.edgeFinset.card at hm
    omega
  let g : Fin 3 → Sym2 V := fun l => s(f (eightPaths l (i l)), f (eightPaths l (j l)))
  have hgD : ∀ l, g l∈D := by
    intro l
    have hne : i l≠j l := by intro h; have hh := hij l; rw [h] at hh; omega
    have hh : f (eightPaths l (i l))≠f (eightPaths l (j l)) :=
      fun h => hne (eightPaths_injective l (f.injective h))
    apply Finset.mem_sdiff.mpr
    constructor
    · simpa [g] using hh
    · simpa [g] using hmiss l
  have hginj : Function.Injective g := by
    intro l m he
    by_contra hne
    apply eightPaths_disjoint l m hne (i l) (j l) (i m) (j m) (hij l) (hij m)
    change s(f (eightPaths l (i l)),f (eightPaths l (j l))) =
      s(f (eightPaths m (i m)),f (eightPaths m (j m))) at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Or.inl ⟨f.injective h.1,f.injective h.2⟩
    · exact Or.inr ⟨f.injective h.1,f.injective h.2⟩
  have hsub : Finset.univ.image g ⊆ D := by
    intro v hv
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv
    exact hgD l
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hginj,Finset.card_univ,Fintype.card_fin] at hcard
  omega

theorem cycle9_of_near_clique_and_exterior {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (hc : C.card = 8)
    (hm : 26 ≤ edgeCount (G.induce (C : Set V)))
    (w : V) (hw : w ∉ C) (ha : 2 ≤ cutDegree G C w) :
    ∃ p : Fin 9 → V, CycleSequence G (by decide) p := by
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
  have hn : Fintype.card (C : Set V) = 8 := (Fintype.card_coe C).trans hc
  obtain ⟨p,hp,hp0,hp7⟩ := near_clique8_hamilton_connected K hn hm
    ⟨x,hxC⟩ ⟨y,hyC⟩ (fun h => hyx (congrArg Subtype.val h).symm)
  let q : Fin 8 → V := fun i => (p i).val
  have hq : PathSequence G q := by
    refine ⟨fun i j h => hp.1 (Subtype.ext h),?_⟩
    intro i j hij
    exact hp.2 i j hij
  have hq0 : q 0 = x := congrArg Subtype.val hp0
  have hq7 : q 7 = y := congrArg Subtype.val hp7
  apply common_end_neighbor_cycle G (by decide : 0 < 8) q hq w
  · intro i he
    exact hw (he ▸ (p i).property)
  · rw [show (⟨0,by decide⟩ : Fin 8) = 0 from rfl,hq0]
    exact G.symm ((mem_neighbors_iff G w x).mp hxn)
  · rw [show (⟨8-1,by decide⟩ : Fin 8) = 7 from rfl,hq7]
    exact G.symm ((mem_neighbors_iff G w y).mp hyn)


#print axioms near_clique8_hamilton_connected
#print axioms cycle9_of_near_clique_and_exterior
end Erdos580
