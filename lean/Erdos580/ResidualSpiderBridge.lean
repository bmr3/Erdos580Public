import Erdos580.Spider444
import Erdos580.Screening

namespace Erdos580
open GraphConnection Screening

/-- A checked partial embedding in a cycle with one outside vertex.
Only the parents of omitted leaves must be mapped to the cycle. -/
def BridgeLayout {c : Nat} (T : SimpleGraph (Fin 13)) (A : Finset (Fin 13))
    (i j : Fin c) (p : Fin 13 → Option (Fin c)) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, p u = p v → u = v) ∧
  (∀ u ∈ A, ∀ v ∈ A, T.Adj u v → (cycleBridge i (cycleOffset i j)).Adj (p u) (p v)) ∧
  (∀ x, x ∉ A → ∃ y ∈ A, p y ≠ none ∧ ∀ z, T.Adj x z → z = y)

instance bridgeLayoutDecidable {c : Nat} (T : SimpleGraph (Fin 13)) [DecidableRel T.Adj]
    (A : Finset (Fin 13)) (i j : Fin c) (p : Fin 13 → Option (Fin c)) :
    Decidable (BridgeLayout T A i j p) := by
  unfold BridgeLayout
  infer_instance

theorem bridge_layout_sound {V : Type*} [Fintype V] [DecidableEq V] {c : Nat}
    (G : SimpleGraph V) (T : SimpleGraph (Fin 13)) (A : Finset (Fin 13))
    (f : Fin c → V) (s : V) (i j : Fin c) (p : Fin 13 → Option (Fin c))
    (hf : Function.Injective f) (hs : ∀ x, f x ≠ s)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hi : G.Adj s (f i)) (hj : G.Adj s (f (cycleOffset i j)))
    (hdeg : ∀ u, 13 ≤ (neighbors G (f u)).card)
    (hok : BridgeLayout T A i j p) : Contains G T := by
  classical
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
        change y = i ∨ y = cycleOffset i j at h
        rcases h with rfl | h
        · exact hi
        · simpa only [eval,h] using hj
    | some x =>
      cases v with
      | none =>
        change x = i ∨ x = cycleOffset i j at h
        rcases h with rfl | h
        · exact G.symm hi
        · simpa only [eval,h] using G.symm hj
      | some y => exact hcycle x y h
  apply restore_leaves G T A (eval ∘ p)
  constructor
  · intro u hu v hv he
    exact hok.1 u hu v hv (heval he)
  · intro u hu v hv huv
    exact hedge _ _ (hok.2.1 u hu v hv huv)
  · intro x hx
    obtain ⟨y,hy,hn,hadj⟩ := hok.2.2 x hx
    refine ⟨y,hy,hadj,?_⟩
    cases he : p y with
    | none => exact False.elim (hn he)
    | some z => simpa only [Function.comp_apply,he,eval] using hdeg z

/-- Finite combinatorial bound on a cyclic neighborhood avoiding offsets
which would permit a checked bridge embedding. -/
def AvoidOffsets {c : Nat} (D : Finset Nat) (B : Finset (Fin c)) : Prop :=
  ∀ i j : Fin c, i ∈ B → j.val ∈ D → cycleOffset i j ∉ B

instance avoidOffsetsDecidable {c : Nat} (D : Finset Nat) (B : Finset (Fin c)) :
    Decidable (AvoidOffsets D B) := by
  unfold AvoidOffsets
  infer_instance

theorem cycle_neighbor_cap_of_layout {V : Type*} [Fintype V] [DecidableEq V] {c : Nat}
    (G : SimpleGraph V) (T : SimpleGraph (Fin 13)) (A : Finset (Fin 13))
    (f : Fin c → V) (s : V) (D : Finset Nat) (b : Nat)
    (hf : Function.Injective f) (hs : ∀ x, f x ≠ s)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hdeg : ∀ i, 13 ≤ (neighbors G (f i)).card)
    (hfree : ¬ Contains G T)
    (layouts : ∀ i j : Fin c, j.val ∈ D → ∃ p, BridgeLayout T A i j p)
    (bound : ∀ B : Finset (Fin c), AvoidOffsets D B → B.card ≤ b) :
    cutDegree G (Finset.univ.image f) s ≤ b := by
  classical
  let B := Finset.univ.filter (fun i : Fin c => G.Adj s (f i))
  have havoid : AvoidOffsets D B := by
    intro i j hi hd hj
    obtain ⟨p,hp⟩ := layouts i j hd
    exact hfree (bridge_layout_sound G T A f s i j p hf hs hcycle
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hdeg hp)
  have hB := bound B havoid
  have he : B.image f = neighbors G s ∩ Finset.univ.image f := by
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
  rw [← he,Finset.card_image_of_injective B hf]
  exact hB

open scoped BigOperators

/-- Generalization of the existing spider444 long-cycle argument.
The finite layout and cyclic bound suffice whenever the degree budget
is strictly insufficient. No hypothesis about a longest cycle is used. -/
theorem contains_of_bridge_degree_budget {V : Type*} [Fintype V] [DecidableEq V]
    {c : Nat} (G : SimpleGraph V) (T : SimpleGraph (Fin 13))
    (L : Finset V) (f : Fin c → V) (A : Finset (Fin 13))
    (D : Finset Nat) (b : Nat)
    (hf : Function.Injective f) (hL : ∀ i, f i ∈ L)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hdeg : ∀ x ∈ L, 13 ≤ (neighbors G x).card)
    (hS : Lᶜ.card = 13)
    (budget : 2 * edgeCount (G.induce (L : Set V)) + 13*b < 13*c)
    (layouts : ∀ i j : Fin c, j.val ∈ D → ∃ p, BridgeLayout T A i j p)
    (bound : ∀ B : Finset (Fin c), AvoidOffsets D B → B.card ≤ b) :
    Contains G T := by
  classical
  by_contra hfree
  let C := Finset.univ.image f
  have hC : C ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hL i
  have hcard : C.card = c := by
    simp [C,Finset.card_image_of_injective _ hf]
  have hcap : cutEdges G C Lᶜ ≤ 13*b := by
    have hb := cutEdges_degree_upper G C Lᶜ b (by
      intro s hs
      have hs' : s ∉ L := Finset.mem_compl.mp hs
      have hne : ∀ i, f i ≠ s := fun i he => hs' (he ▸ hL i)
      exact cycle_neighbor_cap_of_layout G T A f s D b hf hne hcycle
        (fun i => hdeg _ (hL i)) hfree layouts bound)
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
  omega

#print axioms bridge_layout_sound
#print axioms cycle_neighbor_cap_of_layout
#print axioms contains_of_bridge_degree_budget
end Erdos580
