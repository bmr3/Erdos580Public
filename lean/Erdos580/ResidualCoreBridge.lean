import Erdos580.CoreExtension
import Erdos580.CycleRelabel
import Erdos580.Screening

namespace Erdos580
open GraphConnection Screening

/-- Relabeling the high side by any finite equivalence preserves the
edge count used by the archived certificates. -/
theorem edgeCount_comap_equiv {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (H : SimpleGraph B) (e : A ≃ B) :
    edgeCount (H.comap e) = edgeCount H := by
  classical
  unfold edgeCount
  simp only [SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr (SimpleGraph.Iso.comap e H).mapEdgeSet

/-- A certificate for a labeled graph on k vertices can be applied to
the actual high side; the induced core is then extended by its leaves.
The embedding of the target core in the certified pattern is explicit. -/
theorem lift_high_core_certificate {k d : Nat}
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k))
    (A : Finset (Fin k)) (hA : LeafCore T A)
    (hL : (high G k).card = k)
    (F : SimpleGraph (Fin d))
    (hmap : Contains F (T.induce (A : Set (Fin k))))
    (m : Nat) (hm : m ≤ edgeCount (G.induce (high G k : Set (Fin (2*k)))))
    (cert : ∀ H : SimpleGraph (Fin k), m ≤ edgeCount H → Contains H F) :
    Contains G T := by
  classical
  let L := high G k
  let K := G.induce (L : Set (Fin (2*k)))
  have hc : Fintype.card (L : Set (Fin (2*k))) = k := by
    exact (Fintype.card_coe L).trans hL
  let e : Fin k ≃ (L : Set (Fin (2*k))) :=
    (Fintype.equivFinOfCardEq hc).symm
  have hcount : edgeCount (K.comap e) = edgeCount K :=
    edgeCount_comap_equiv K e
  have hcert : Contains (K.comap e) F := cert _ (by rw [hcount]; exact hm)
  obtain ⟨f,hf,ha⟩ := contains_comap K F e e.injective hcert
  obtain ⟨g,hg,hb⟩ := hmap
  apply contains_of_induced_core G T A L hA
  · intro v hv
    rw [Fintype.card_fin]
    exact (mem_high_iff G k v).mp hv
  · exact ⟨f ∘ g,hf.comp hg,fun {u v} h => ha (hb h)⟩

/-- Transfer the long-cycle hypothesis and the density bound before
applying one of the fourteen original nine-vertex core theorems. -/
theorem lift_archived_long_cycle_core
    (G : SimpleGraph (Fin 26)) (T : SimpleGraph (Fin 13))
    (A : Finset (Fin 13)) (hA : LeafCore T A)
    (hL : (high G 13).card = 13)
    (F : SimpleGraph (Fin 9))
    (hmap : Contains F (T.induce (A : Set (Fin 13))))
    (m : Nat) (hm : m ≤ edgeCount (G.induce (high G 13 : Set (Fin 26))))
    (hcycle : ∃ c : Nat, 8 ≤ c ∧
      Contains (G.induce (high G 13 : Set (Fin 26))) (pattern c (cycleEdges c)))
    (cert : ∀ H : SimpleGraph (Fin 13), m ≤ edgeCount H →
      (∃ c : Nat, 8 ≤ c ∧ CycleAt H c) → Contains H F) :
    Contains G T := by
  classical
  let L := high G 13
  let K := G.induce (L : Set (Fin 26))
  have hc : Fintype.card (L : Set (Fin 26)) = 13 := by
    exact (Fintype.card_coe L).trans hL
  let e : Fin 13 ≃ (L : Set (Fin 26)) :=
    (Fintype.equivFinOfCardEq hc).symm
  have hcount : edgeCount (K.comap e) = edgeCount K :=
    edgeCount_comap_equiv K e
  obtain ⟨c,h8,f,hf,ha⟩ := hcycle
  have hcy : CycleAt (K.comap e) c := by
    refine ⟨e.symm ∘ f,e.symm.injective.comp hf,?_⟩
    intro u v huv
    change K.Adj (e (e.symm (f u))) (e (e.symm (f v)))
    simpa only [e.apply_symm_apply] using ha huv
  obtain ⟨g,hg,hb⟩ := contains_comap K F e e.injective
    (cert _ (by rw [hcount]; exact hm) ⟨c,h8,hcy⟩)
  obtain ⟨p,hp,hd⟩ := hmap
  apply contains_of_induced_core G T A L hA
  · intro v hv
    rw [Fintype.card_fin]
    exact (mem_high_iff G 13 v).mp hv
  · exact ⟨g ∘ p,hg.comp hp,fun {u v} h => hb (hd h)⟩

#print axioms edgeCount_comap_equiv
#print axioms lift_high_core_certificate
#print axioms lift_archived_long_cycle_core

/-- A decidable witness for recovering the target from a certified
nine-vertex pattern. All adjacency and injectivity obligations are
checked on the actual target labels. -/
structure ArchivedCoreRow where
  A : Finset (Fin 13)
  image : Array (Fin 9)

def ArchivedCoreRow.f (r : ArchivedCoreRow) (u : Fin 13) : Fin 9 :=
  r.image[u.val]?.getD 0

def ArchivedCoreOK (es core : Edges) (r : ArchivedCoreRow) : Prop :=
  LeafCore (pattern 13 es) r.A ∧
  (∀ u ∈ r.A, ∀ v ∈ r.A, r.f u = r.f v → u = v) ∧
  (∀ u ∈ r.A, ∀ v ∈ r.A, (pattern 13 es).Adj u v →
    (pattern 9 core).Adj (r.f u) (r.f v))

instance archivedCoreOKDecidable (es core : Edges) (r : ArchivedCoreRow) :
    Decidable (ArchivedCoreOK es core r) := by
  letI : DecidableRel (pattern 13 es).Adj := patternDecidable 13 es
  letI : DecidableRel (pattern 9 core).Adj := patternDecidable 9 core
  unfold ArchivedCoreOK LeafCore
  infer_instance

theorem archivedCoreOK_sound (es core : Edges) (r : ArchivedCoreRow)
    (hr : ArchivedCoreOK es core r)
    (G : SimpleGraph (Fin 26)) (hL : (high G 13).card = 13)
    (m : Nat) (hm : m ≤ edgeCount (G.induce (high G 13 : Set (Fin 26))))
    (hcycle : ∃ c : Nat, 8 ≤ c ∧
      Contains (G.induce (high G 13 : Set (Fin 26))) (pattern c (cycleEdges c)))
    (cert : ∀ H : SimpleGraph (Fin 13), m ≤ edgeCount H →
      (∃ c : Nat, 8 ≤ c ∧ CycleAt H c) → Contains H (pattern 9 core)) :
    Contains G (pattern 13 es) := by
  obtain ⟨hA,hi,ha⟩ := hr
  have hmap : Contains (pattern 9 core) ((pattern 13 es).induce (r.A : Set (Fin 13))) := by
    refine ⟨fun u => r.f u.val,?_,?_⟩
    · intro u v h
      exact Subtype.ext (hi u.val u.property v.val v.property h)
    · intro u v h
      exact ha u.val u.property v.val v.property h
  exact lift_archived_long_cycle_core G (pattern 13 es) r.A hA hL _ hmap m hm hcycle cert

#print axioms archivedCoreOK_sound

/-- The equality shape for the circumference-seven extremal bound:
two copies of K7 sharing exactly vertex 6. -/
def twoClique7Edges : Edges :=
  (List.range 13).flatMap (fun u => (List.range 13).filterMap (fun v =>
    if u < v ∧ (v ≤ 6 ∨ 6 ≤ u) then some (u,v) else none))

/-- A concrete core embedding into the two-clique equality shape suffices;
no longest-cycle premise is needed in this branch. -/
theorem archivedCoreOK_of_high_contains (es core : Edges) (r : ArchivedCoreRow)
    (hr : ArchivedCoreOK es core r)
    (G : SimpleGraph (Fin 26))
    (hcore : Contains (G.induce (high G 13 : Set (Fin 26))) (pattern 9 core)) :
    Contains G (pattern 13 es) := by
  classical
  obtain ⟨hA,hi,ha⟩ := hr
  obtain ⟨f,hf,hAdj⟩ := hcore
  apply contains_of_induced_core G (pattern 13 es) r.A (high G 13) hA
  · intro v hv
    rw [Fintype.card_fin]
    exact (mem_high_iff G 13 v).mp hv
  · refine ⟨fun u => f (r.f u.val),?_,?_⟩
    · intro u v h
      exact Subtype.ext (hi u.val u.property v.val v.property (hf h))
    · intro u v h
      exact hAdj (ha u.val u.property v.val v.property h)

/-- Transfer a checked embedding of the certified core in the equality
shape to an arbitrary normalized host containing that shape. -/
theorem archivedCoreOK_of_twoClique7 (es core : Edges) (r : ArchivedCoreRow)
    (hr : ArchivedCoreOK es core r)
    (G : SimpleGraph (Fin 26))
    (hshape : Contains (G.induce (high G 13 : Set (Fin 26)))
      (pattern 13 twoClique7Edges))
    (hmap : Contains (pattern 13 twoClique7Edges) (pattern 9 core)) :
    Contains G (pattern 13 es) := by
  obtain ⟨f,hf,ha⟩ := hshape
  obtain ⟨g,hg,hb⟩ := hmap
  exact archivedCoreOK_of_high_contains es core r hr G
    ⟨f ∘ g,hf.comp hg,fun {u v} h => ha (hb h)⟩

#print axioms archivedCoreOK_of_high_contains
#print axioms archivedCoreOK_of_twoClique7

end Erdos580
