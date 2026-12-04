import Erdos580.GraphConnection
import Erdos580.RefinedPeeling
import Erdos580.LeafExtension

namespace Erdos580
open GraphConnection
open scoped BigOperators

/-- The 10-vertex core of the (4,4,4) spider. Vertex 7 is the first
vertex on the third arm; the three original leaf parents are 3,6,9. -/
def spider444CoreEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(0,7),(7,8),(8,9)]

def spider444Edges : List (Nat × Nat) :=
  spider444CoreEdges ++ [(3,10),(6,11),(9,12)]

/-- A canonical cycle with a single external vertex adjacent to i,j. -/
def cycleBridge {c : Nat} (i j : Fin c) : SimpleGraph (Option (Fin c)) where
  Adj
    | none, none => False
    | none, some x => x=i ∨ x=j
    | some x, none => x=i ∨ x=j
    | some x, some y => (pattern c (cycleEdges c)).Adj x y
  symm := by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact (pattern c (cycleEdges c)).symm h
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some x =>
      change (pattern c (cycleEdges c)).Adj x x at h
      exact h.ne rfl⟩

instance cycleBridgeDecidable {c : Nat} (i j : Fin c) :
    DecidableRel (cycleBridge i j).Adj := by
  intro u v
  cases u <;> cases v <;> simp only [cycleBridge] <;> infer_instance

def cycleOffset {c : Nat} (i j : Fin c) : Fin c :=
  ⟨(i.val+j.val)%c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def offsetNat {c : Nat} (i : Fin c) (d : Nat) : Fin c :=
  ⟨(i.val+d)%c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The two arms use the six cyclic positions around i.
The third goes through none to the free position j, then one step
farther into the free segment. -/
def spider444Placement {c : Nat} (i j : Fin c) (u : Fin 10) :
    Option (Fin c) :=
  match u.val with
  | 0 => some i
  | 1 => some (offsetNat i 1)
  | 2 => some (offsetNat i 2)
  | 3 => some (offsetNat i 3)
  | 4 => some (offsetNat i (c-1))
  | 5 => some (offsetNat i (c-2))
  | 6 => some (offsetNat i (c-3))
  | 7 => none
  | 8 => some (cycleOffset i j)
  | _ => some (offsetNat i (if j.val=c-4 then j.val-1 else j.val+1))

def spider444PlacementOK {c : Nat} (i j : Fin c) : Prop :=
  (∀ u v : Fin 10, spider444Placement i j u=spider444Placement i j v → u=v) ∧
  (∀ u v : Fin 10, (pattern 10 spider444CoreEdges).Adj u v →
    (cycleBridge i (cycleOffset i j)).Adj
      (spider444Placement i j u) (spider444Placement i j v)) ∧
  (∀ u : Fin 10, u.val ≠ 7 → spider444Placement i j u ≠ none)

instance spider444PlacementDecidable {c : Nat} (i j : Fin c) :
    Decidable (spider444PlacementOK i j) := by
  unfold spider444PlacementOK
  infer_instance

theorem spider444_placement12 : ∀ i j : Fin 12,
    4 ≤ j.val → j.val ≤ 8 → spider444PlacementOK i j := by native_decide

theorem spider444_placement13 : ∀ i j : Fin 13,
    4 ≤ j.val → j.val ≤ 9 → spider444PlacementOK i j := by native_decide

/-- Actual graph embedding, not just a numerical check. All core images
except position 7 are on the cycle. -/
theorem spider444_core_bridge {V : Type*} {c : Nat}
    (G : SimpleGraph V) (f : Fin c → V) (s : V) (i j : Fin c)
    (hf : Function.Injective f) (hs : ∀ x, f x ≠ s)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hi : G.Adj s (f i)) (hj : G.Adj s (f (cycleOffset i j)))
    (hok : spider444PlacementOK i j) :
    ∃ g : Fin 10 → V, Function.Injective g ∧
      (∀ u v, (pattern 10 spider444CoreEdges).Adj u v → G.Adj (g u) (g v)) ∧
      (∀ u, u.val ≠ 7 → ∃ x, g u=f x) := by
  let eval : Option (Fin c) → V := fun u =>
    match u with | none => s | some x => f x
  have heval : Function.Injective eval := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some y => exact False.elim (hs y h.symm)
    | some x =>
      cases v with
      | none => exact False.elim (hs x h)
      | some y => exact congrArg some (hf h)
  have hedge : ∀ u v, (cycleBridge i (cycleOffset i j)).Adj u v →
      G.Adj (eval u) (eval v) := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => exact False.elim h
      | some y =>
        change y=i ∨ y=cycleOffset i j at h
        rcases h with rfl | h
        · exact hi
        · simpa only [eval,h] using hj
    | some x =>
      cases v with
      | none =>
        change x=i ∨ x=cycleOffset i j at h
        rcases h with rfl | h
        · exact G.symm hi
        · simpa only [eval,h] using G.symm hj
      | some y => exact hcycle x y h
  refine ⟨eval ∘ spider444Placement i j, heval.comp (fun _ _ h => hok.1 _ _ h),?_,?_⟩
  · intro u v h
    exact hedge _ _ (hok.2.1 u v h)
  · intro u hu
    have h := hok.2.2 u hu
    cases he : spider444Placement i j u with
    | none => exact False.elim (h he)
    | some x => exact ⟨x,by simp [Function.comp_def,he,eval]⟩

/-- Transfer the core embedding to the full spider, using the high
degree of each of the three leaf parents. -/
theorem spider444_extend_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (g : Fin 10 → V)
    (hgi : Function.Injective g)
    (hga : ∀ u v, (pattern 10 spider444CoreEdges).Adj u v → G.Adj (g u) (g v))
    (hdeg : ∀ u : Fin 10, u.val=3 ∨ u.val=6 ∨ u.val=9 →
      13 ≤ (neighbors G (g u)).card) :
    Contains G (pattern 13 spider444Edges) := by
  classical
  let A : Finset (Fin 13) := Finset.univ.filter (fun x => x.val < 10)
  let f : Fin 13 → V := fun x => if h : x.val < 10 then g ⟨x.val,h⟩ else g 0
  have hmem : ∀ x : Fin 13, x ∈ A ↔ x.val < 10 := by
    intro x
    simp [A]
  have hrestrict : ∀ u v : Fin 10,
      (pattern 13 spider444Edges).Adj (Fin.castLE (by decide) u)
        (Fin.castLE (by decide) v) → (pattern 10 spider444CoreEdges).Adj u v := by
    native_decide
  have hparents : ∀ x : Fin 13, ¬ x.val < 10 →
      ∃ p : Fin 10, (p.val=3 ∨ p.val=6 ∨ p.val=9) ∧
        ∀ y : Fin 13, (pattern 13 spider444Edges).Adj x y →
          y=Fin.castLE (by decide) p := by native_decide
  apply restore_leaves G (pattern 13 spider444Edges) A f
  constructor
  · intro u hu v hv he
    change u ∈ A at hu
    change v ∈ A at hv
    have hu' := (hmem u).mp hu
    have hv' := (hmem v).mp hv
    have h : g ⟨u.val,hu'⟩ = g ⟨v.val,hv'⟩ := by simpa [f,hu',hv'] using he
    apply Fin.ext
    exact congrArg (fun x : Fin 10 => x.val) (hgi h)
  · intro u hu v hv huv
    have hu' := (hmem u).mp hu
    have hv' := (hmem v).mp hv
    let u' : Fin 10 := ⟨u.val,hu'⟩
    let v' : Fin 10 := ⟨v.val,hv'⟩
    have he : (pattern 10 spider444CoreEdges).Adj u' v' :=
      hrestrict u' v' huv
    simpa [f,hu',hv',u',v'] using hga u' v' he
  · intro x hx
    obtain ⟨p,hp,hu⟩ := hparents x (fun h => hx ((hmem x).mpr h))
    let q : Fin 13 := Fin.castLE (by decide) p
    have hq : q.val < 10 := p.isLt
    refine ⟨q,(hmem q).mpr hq,hu,?_⟩
    simpa [f,hq,q] using hdeg p hp

/-- Cyclic forbidden differences: every subset of a 12- or 13-cycle
avoiding all offsets from 4 to c-4 has cardinality at most four. -/
def avoids444Offsets {c : Nat} (A : Finset (Fin c)) : Prop :=
  ∀ i j : Fin c, i ∈ A → 4 ≤ j.val → j.val ≤ c-4 →
    cycleOffset i j ∉ A

instance avoids444OffsetsDecidable {c : Nat} (A : Finset (Fin c)) :
    Decidable (avoids444Offsets A) := by
  unfold avoids444Offsets
  infer_instance

theorem avoids444_card12 : ∀ A : Finset (Fin 12),
    avoids444Offsets A → A.card ≤ 4 := by native_decide

theorem avoids444_card13 : ∀ A : Finset (Fin 13),
    avoids444Offsets A → A.card ≤ 4 := by native_decide

/-- For the exceptional spider, a sufficiently high-degree cycle
of length 12 or 13 forces each outside vertex to see at most four
cycle vertices if the full spider is absent. -/
theorem spider444_cycle_neighbor_cap {V : Type*} [Fintype V] [DecidableEq V]
    {c : Nat} (G : SimpleGraph V) (f : Fin c → V) (s : V)
    (hc : c=12 ∨ c=13)
    (hf : Function.Injective f) (hs : ∀ i, f i ≠ s)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hdeg : ∀ i, 13 ≤ (neighbors G (f i)).card)
    (hfree : ¬ Contains G (pattern 13 spider444Edges)) :
    cutDegree G (Finset.univ.image f) s ≤ 4 := by
  classical
  let A := Finset.univ.filter (fun i : Fin c => G.Adj s (f i))
  have havoid : avoids444Offsets A := by
    intro i j hi hlow hhigh hj
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    have hok : spider444PlacementOK i j := by
      rcases hc with h | h
      · subst c
        exact spider444_placement12 i j hlow hhigh
      · subst c
        exact spider444_placement13 i j hlow hhigh
    obtain ⟨g,hgi,hga,hg⟩ :=
      spider444_core_bridge G f s i j hf hs hcycle ha hb hok
    apply hfree (spider444_extend_core G g hgi hga ?_)
    intro u hu
    have hn : u.val ≠ 7 := by omega
    obtain ⟨x,hx⟩ := hg u hn
    rw [hx]
    exact hdeg x
  have hA : A.card ≤ 4 := by
    rcases hc with h | h
    · subst c
      exact avoids444_card12 A havoid
    · subst c
      exact avoids444_card13 A havoid
  have he : A.image f = neighbors G s ∩ Finset.univ.image f := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G s (f i)).mpr
        (Finset.mem_filter.mp hi).2,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    · intro hv
      obtain ⟨hn,hi⟩ := Finset.mem_inter.mp hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(mem_neighbors_iff G s (f i)).mp hn⟩,rfl⟩
  unfold cutDegree
  rw [← he,Finset.card_image_of_injective A hf]
  exact hA

#print axioms spider444_placement12
#print axioms spider444_placement13
#print axioms spider444_core_bridge
#print axioms spider444_extend_core
#print axioms avoids444_card12
#print axioms avoids444_card13
#print axioms spider444_cycle_neighbor_cap

/-- Complete the long-cycle case of Section 6.4: a normalized high
side L with at most 51 internal edges and a 12/13-cycle cannot avoid
the exceptional spider. No classification or 84-core certificate needed. -/
theorem spider444_long_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {c : Nat} (G : SimpleGraph V) (L : Finset V) (f : Fin c → V)
    (hc : c=12 ∨ c=13)
    (hf : Function.Injective f)
    (hL : ∀ i, f i ∈ L)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hdeg : ∀ x ∈ L, 13 ≤ (neighbors G x).card)
    (hS : Lᶜ.card = 13)
    (hm : edgeCount (G.induce (L : Set V)) ≤ 51) :
    Contains G (pattern 13 spider444Edges) := by
  classical
  by_contra hfree
  let C := Finset.univ.image f
  have hC : C ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hL i
  have hcard : C.card=c := by
    simp [C,Finset.card_image_of_injective _ hf]
  have hcap : cutEdges G C Lᶜ ≤ 52 := by
    have hb := cutEdges_degree_upper G C Lᶜ 4 (by
      intro s hs
      have hs' : s ∉ L := Finset.mem_compl.mp hs
      have hne : ∀ i, f i ≠ s := fun i he => hs' (he ▸ hL i)
      exact spider444_cycle_neighbor_cap G f s hc hf hne hcycle
        (fun i => hdeg _ (hL i)) hfree)
    rw [hS] at hb
    omega
  have hinside : cutEdges G C L ≤ 2*edgeCount (G.induce (L : Set V)) := by
    have hsplit := cutEdges_split_right G L L C hC
    rw [cutEdges_symm G L C] at hsplit
    have hi := internal_degree_sum G L
    change cutEdges G L L = 2*edgeCount (G.induce (L : Set V)) at hi
    omega
  have hlo : 13*c ≤ cutEdges G C L + cutEdges G C Lᶜ := by
    have hsum : 13*C.card ≤ ∑ x ∈ C, (neighbors G x).card := by
      calc
        13*C.card = ∑ x ∈ C, 13 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ C, (neighbors G x).card :=
          Finset.sum_le_sum (fun x hx => hdeg x (hC hx))
    have hsplit : (∑ x ∈ C, (neighbors G x).card) =
        cutEdges G C L + cutEdges G C Lᶜ := by
      unfold cutEdges
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      exact degree_split G L x
    rw [hcard,hsplit] at hsum
    exact hsum
  rcases hc with h | h <;> omega

#print axioms spider444_long_cycle

end Erdos580
