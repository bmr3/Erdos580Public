import Erdos580.GraphEncoding

namespace Erdos580.GraphConnection

/-- Any two injections into a finite type agree after a permutation of that type. -/
theorem extend_pair {A B : Type*} [Finite B] (f g : A → B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : Equiv.Perm B, ∀ a, e (f a) = g a := by
  classical
  let F := Equiv.ofInjective f hf
  let G := Equiv.ofInjective g hg
  let E := F.symm.trans G
  refine ⟨E.extendSubtype, ?_⟩
  intro a
  have hmem : f a ∈ Set.range f := ⟨a,rfl⟩
  rw [Equiv.extendSubtype_apply_of_mem E (f a) hmem]
  change ((G (F.symm ⟨f a,hmem⟩)) : B) = g a
  have h : F.symm ⟨f a,hmem⟩ = a := by
    apply F.injective
    simp [F]
  rw [h]
  rfl

theorem contains_comap {A B W : Type*} (G : SimpleGraph B)
    (T : SimpleGraph W) (f : A → B) (hf : Function.Injective f)
    (h : Contains (G.comap f) T) : Contains G T := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨f ∘ g, hf.comp hg, ?_⟩
  intro u v huv
  exact he huv

theorem edgeCount_comap_perm (G : SimpleGraph (Fin 13)) (e : Equiv.Perm (Fin 13)) :
    edgeCount (G.comap e) = edgeCount G := by
  classical
  unfold edgeCount
  simp only [SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr (SimpleGraph.Iso.comap e G).mapEdgeSet

def CycleAt (G : SimpleGraph (Fin 13)) (c : Nat) : Prop :=
  Contains G (pattern c (cycleEdges c))

theorem cycle_size_le (G : SimpleGraph (Fin 13)) (c : Nat)
    (h : CycleAt G c) : c ≤ 13 := by
  obtain ⟨f,hf,_⟩ := h
  simpa using (Fintype.card_le_of_injective f hf)

/-- A finite check of fixed edges establishes that an arbitrary cycle may be
    relabeled to the canonical cycle expected by a certificate. -/
def FixedComplete (c : Nat) (hc : c ≤ 13) (fixed : Finset Nat) : Prop :=
  ∀ u v : Fin 13, u ≠ v → edgeCode u v ∈ fixed →
    ∃ i j : Fin c, Fin.castLE hc i = u ∧ Fin.castLE hc j = v ∧
      (pattern c (cycleEdges c)).Adj i j

instance fixedCompleteDecidable (c : Nat) (hc : c ≤ 13) (fixed : Finset Nat) :
    Decidable (FixedComplete c hc fixed) := by
  unfold FixedComplete
  infer_instance

theorem exclusion_without_labels
    (G : SimpleGraph (Fin 13)) (core : List (Nat × Nat)) (c m : Nat)
    (hc : c ≤ 13) (fixed : Finset Nat)
    (hfixed : FixedComplete c hc fixed)
    (cert : ∀ H : SimpleGraph (Fin 13), m ≤ edgeCount H →
      HasFixed H fixed → Absent H core c → False)
    (hm : m ≤ edgeCount G) (hcycle : CycleAt G c) (ha : Absent G core c) : False := by
  classical
  obtain ⟨f,hf,hadj⟩ := hcycle
  obtain ⟨e,he⟩ := extend_pair (Fin.castLE hc) f (Fin.castLE_injective hc) hf
  apply cert (G.comap e)
  · rw [edgeCount_comap_perm]
    exact hm
  · intro u v hne hcode
    obtain ⟨i,j,hi,hj,hij⟩ := hfixed u v hne hcode
    change G.Adj (e u) (e v)
    rw [← hi,← hj,he i,he j]
    exact hadj hij
  · refine ⟨?_,?_⟩
    · intro h
      exact ha.1 (contains_comap G _ e e.injective h)
    · intro p hp hthree h
      exact ha.2 p hp hthree (contains_comap G _ e e.injective h)

#print axioms extend_pair
#print axioms exclusion_without_labels
end Erdos580.GraphConnection
