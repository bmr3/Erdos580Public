import Erdos580.ResidualSpiderBridge
import Erdos580.LongCycle
import Erdos580.EdgeCounts

namespace Erdos580
open GraphConnection Screening
open scoped BigOperators

def ShortBridgeLayout {k c : Nat} (T : SimpleGraph (Fin k)) (A : Finset (Fin k))
    (i j : Fin c) (p : Fin k → Option (Fin c)) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, p u = p v → u = v) ∧
  (∀ u ∈ A, ∀ v ∈ A, T.Adj u v → (cycleBridge i (cycleOffset i j)).Adj (p u) (p v)) ∧
  (∀ x, x ∉ A → ∃ y ∈ A, p y ≠ none ∧ ∀ z, T.Adj x z → z = y)

instance shortBridgeLayoutDecidable {k c : Nat} (T : SimpleGraph (Fin k)) [DecidableRel T.Adj]
    (A : Finset (Fin k)) (i j : Fin c) (p : Fin k → Option (Fin c)) :
    Decidable (ShortBridgeLayout T A i j p) := by
  unfold ShortBridgeLayout
  infer_instance

theorem short_bridge_layout_sound {V : Type*} [Fintype V] [DecidableEq V] {k c : Nat}
    (G : SimpleGraph V) (T : SimpleGraph (Fin k)) (A : Finset (Fin k))
    (f : Fin c → V) (s : V) (i j : Fin c) (p : Fin k → Option (Fin c))
    (hf : Function.Injective f) (hs : ∀ x, f x ≠ s)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hi : G.Adj s (f i)) (hj : G.Adj s (f (cycleOffset i j)))
    (hdeg : ∀ u, k ≤ (neighbors G (f u)).card)
    (hok : ShortBridgeLayout T A i j p) : Contains G T := by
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
    | some z => simpa only [Fintype.card_fin,Function.comp_apply,he,eval] using hdeg z

/-- Finite combinatorial bound on a cyclic neighborhood avoiding offsets
which would permit a checked bridge embedding. -/
def ShortAvoidOffsets {c : Nat} (D : Finset Nat) (B : Finset (Fin c)) : Prop :=
  ∀ i j : Fin c, i ∈ B → j.val ∈ D → cycleOffset i j ∉ B

instance shortAvoidOffsetsDecidable {c : Nat} (D : Finset Nat) (B : Finset (Fin c)) :
    Decidable (ShortAvoidOffsets D B) := by
  unfold ShortAvoidOffsets
  infer_instance

theorem short_cycle_neighbor_cap {V : Type*} [Fintype V] [DecidableEq V] {k c : Nat}
    (G : SimpleGraph V) (T : SimpleGraph (Fin k)) (A : Finset (Fin k))
    (f : Fin c → V) (s : V) (D : Finset Nat) (b : Nat)
    (hf : Function.Injective f) (hs : ∀ x, f x ≠ s)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hdeg : ∀ i, k ≤ (neighbors G (f i)).card)
    (hfree : ¬ Contains G T)
    (layouts : ∀ i j : Fin c, j.val ∈ D → ∃ p, ShortBridgeLayout T A i j p)
    (bound : ∀ B : Finset (Fin c), ShortAvoidOffsets D B → B.card ≤ b) :
    cutDegree G (Finset.univ.image f) s ≤ b := by
  classical
  let B := Finset.univ.filter (fun i : Fin c => G.Adj s (f i))
  have havoid : ShortAvoidOffsets D B := by
    intro i j hi hd hj
    obtain ⟨p,hp⟩ := layouts i j hd
    exact hfree (short_bridge_layout_sound G T A f s i j p hf hs hcycle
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


/-- Label space of a cycle, one external low vertex, and one external
high vertex. The direct mode has a pendant edge from the cycle to the
external high vertex; the other mode has a two-edge tail through low. -/
abbrev ShortTailVertex (c : Nat) := Option (Option (Fin c))

def shortTailAdj {c : Nat} (direct : Bool) (i : Fin c) :
    ShortTailVertex c → ShortTailVertex c → Prop
  | none, none => False
  | none, some none => direct = false
  | some none, none => direct = false
  | none, some (some x) => direct = false ∧ x = i
  | some (some x), none => direct = false ∧ x = i
  | some none, some none => False
  | some none, some (some x) => direct = true ∧ x = i
  | some (some x), some none => direct = true ∧ x = i
  | some (some x), some (some y) => (pattern c (cycleEdges c)).Adj x y

instance shortTailAdjDecidable {c : Nat} (direct : Bool) (i : Fin c) :
    DecidableRel (shortTailAdj direct i) := by
  intro u v
  rcases u with _ | u <;> rcases v with _ | v
  · exact isFalse id
  · cases v <;> simp only [shortTailAdj] <;> infer_instance
  · cases u <;> simp only [shortTailAdj] <;> infer_instance
  · cases u <;> cases v <;> simp only [shortTailAdj] <;> infer_instance

def ShortTailLayout {k c : Nat} (T : SimpleGraph (Fin k))
    (A : Finset (Fin k)) (direct : Bool) (i : Fin c)
    (p : Fin k → ShortTailVertex c) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, p u = p v → u = v) ∧
  (∀ u ∈ A, ∀ v ∈ A, T.Adj u v → shortTailAdj direct i (p u) (p v)) ∧
  (∀ x, x ∉ A → ∃ y ∈ A, p y ≠ none ∧ ∀ z, T.Adj x z → z = y)

set_option synthInstance.maxSize 4096 in
instance shortTailLayoutDecidable {k c : Nat} (T : SimpleGraph (Fin k))
    [DecidableRel T.Adj] (A : Finset (Fin k)) (direct : Bool) (i : Fin c)
    (p : Fin k → ShortTailVertex c) : Decidable (ShortTailLayout T A direct i p) := by
  unfold ShortTailLayout
  infer_instance

/-- A checked tail placement gives a real embedding; only the cycle
vertices and the exterior high vertex need to meet the degree threshold. -/
theorem short_tail_layout_sound {V : Type*} [Fintype V] [DecidableEq V]
    {k c : Nat} (G : SimpleGraph V) (T : SimpleGraph (Fin k))
    (A : Finset (Fin k)) (f : Fin c → V) (s y : V)
    (direct : Bool) (i : Fin c) (p : Fin k → ShortTailVertex c)
    (hf : Function.Injective f) (hs : ∀ j, f j ≠ s)
    (hy : ∀ j, f j ≠ y) (hsy : s ≠ y)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hdirect : direct = true → G.Adj (f i) y)
    (hvia : direct = false → G.Adj s (f i) ∧ G.Adj s y)
    (hdeg : ∀ j, k ≤ (neighbors G (f j)).card)
    (hdy : k ≤ (neighbors G y).card)
    (hok : ShortTailLayout T A direct i p) : Contains G T := by
  classical
  let eval : ShortTailVertex c → V := fun u =>
    match u with
    | none => s
    | some none => y
    | some (some j) => f j
  have heval : Function.Injective eval := by
    intro u v h
    rcases u with _ | u <;> rcases v with _ | v
    · rfl
    · cases v with
      | none => exact False.elim (hsy h)
      | some j => exact False.elim (hs j h.symm)
    · cases u with
      | none => exact False.elim (hsy h.symm)
      | some j => exact False.elim (hs j h)
    · rcases u with _ | u <;> rcases v with _ | v
      · rfl
      · exact False.elim (hy v h.symm)
      · exact False.elim (hy u h)
      · exact congrArg some (congrArg some (hf h))
  have hedge : ∀ u v, shortTailAdj direct i u v → G.Adj (eval u) (eval v) := by
    intro u v h
    rcases u with _ | u <;> rcases v with _ | v
    · exact False.elim h
    · cases v with
      | none => exact (hvia h).2
      | some j =>
        change direct = false ∧ j = i at h
        obtain ⟨hd,rfl⟩ := h
        exact (hvia hd).1
    · cases u with
      | none => exact G.symm (hvia h).2
      | some j =>
        change direct = false ∧ j = i at h
        obtain ⟨hd,rfl⟩ := h
        exact G.symm (hvia hd).1
    · rcases u with _ | u <;> rcases v with _ | v
      · exact False.elim h
      · change direct = true ∧ v = i at h
        obtain ⟨hd,rfl⟩ := h
        exact G.symm (hdirect hd)
      · change direct = true ∧ u = i at h
        obtain ⟨hd,rfl⟩ := h
        exact hdirect hd
      · exact hcycle _ _ h
  apply restore_leaves G T A (eval ∘ p)
  constructor
  · intro u hu v hv h
    exact hok.1 u hu v hv (heval h)
  · intro u hu v hv h
    exact hedge _ _ (hok.2.1 u hu v hv h)
  · intro x hx
    obtain ⟨v,hv,hn,hadj⟩ := hok.2.2 x hx
    refine ⟨v,hv,hadj,?_⟩
    rw [Fintype.card_fin]
    cases he : p v with
    | none => exact False.elim (hn he)
    | some w =>
      cases w with
      | none => simpa only [Function.comp_apply,he,eval] using hdy
      | some j => simpa only [Function.comp_apply,he,eval] using hdeg j

/-- In a normalized host, a proper high-side cycle always has either
a direct edge to another high vertex or a two-edge tail through low.
The proof uses the already-certified common-neighbor principle. -/
theorem proper_high_cycle_tail {k c : Nat}
    (G : SimpleGraph (Fin (2*k))) (L : Finset (Fin (2*k)))
    (hL : L = high G k) (hcard : L.card = k) (hc : 0 < c) (hck : c < k)
    (f : Fin c → Fin (2*k)) (hf : Function.Injective f) (hfin : ∀ i, f i ∈ L) :
    (∃ i y, y ∈ L ∧ (∀ j, f j ≠ y) ∧ G.Adj (f i) y) ∨
    ∃ i y s, y ∈ L ∧ (∀ j, f j ≠ y) ∧ s ∉ L ∧ G.Adj s (f i) ∧ G.Adj s y := by
  classical
  by_cases h : ∃ i y, y ∈ L ∧ (∀ j, f j ≠ y) ∧ G.Adj (f i) y
  · exact Or.inl h
  right
  let C := Finset.univ.image f
  have hC : C ⊆ L := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfin j
  have hcc : C.card = c := by simp [C,Finset.card_image_of_injective _ hf]
  have hpos : 0 < (L \ C).card := by
    rw [Finset.card_sdiff_of_subset hC,hcard,hcc]
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hpos
  obtain ⟨hyL,hyC⟩ := Finset.mem_sdiff.mp hy
  have hfy : ∀ j, f j ≠ y := fun j he =>
    hyC (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩)
  let i : Fin c := ⟨0,hc⟩
  have hxi : f i ∈ high G k := by rw [← hL]; exact hfin i
  have hyi : y ∈ high G k := by rw [← hL]; exact hyL
  rcases high_adj_or_common G (f i) y hxi hyi (hfy i) with ha | ⟨s,hsx,hsy⟩
  · exact False.elim (h ⟨i,y,hyL,hfy,ha⟩)
  · have hsL : s ∉ L := by
      intro hs
      by_cases hsC : s ∈ C
      · obtain ⟨j,_,he⟩ := Finset.mem_image.mp hsC
        exact h ⟨j,y,hyL,hfy,by rw [he]; exact G.symm hsy⟩
      · have hfs : ∀ j, f j ≠ s := fun j he =>
          hsC (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩)
        exact h ⟨i,s,hs,hfs,hsx⟩
    exact ⟨i,y,s,hyL,hfy,hsL,G.symm hsx,G.symm hsy⟩

/-- A proper cycle and the two explicit tail placements suffice for
any tree whose shortest arm has length two. -/
theorem contains_of_proper_cycle_tail_layout {k c : Nat}
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k))
    (L : Finset (Fin (2*k))) (A B : Finset (Fin k))
    (hL : L = high G k) (hcard : L.card = k) (hc : 0 < c) (hck : c < k)
    (f : Fin c → Fin (2*k)) (hf : Function.Injective f) (hfin : ∀ i, f i ∈ L)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (direct : ∀ i : Fin c, ∃ p, ShortTailLayout T A true i p)
    (via : ∀ i : Fin c, ∃ p, ShortTailLayout T B false i p) :
    Contains G T := by
  classical
  have hdeg : ∀ x ∈ L, k ≤ (neighbors G x).card := by
    intro x hx
    rw [hL] at hx
    exact (mem_high_iff G k x).mp hx
  have hS : Lᶜ.card = k := by
    rw [Finset.card_compl,Fintype.card_fin,hcard]
    omega
  rcases proper_high_cycle_tail G L hL hcard hc hck f hf hfin with
      ⟨i,y,hy,hfy,ha⟩ | ⟨i,y,s,hy,hfy,hs,ha,hb⟩
  · obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < Lᶜ.card by omega)
    have hs' := Finset.mem_compl.mp hs
    obtain ⟨p,hp⟩ := direct i
    exact short_tail_layout_sound G T A f s y true i p hf
      (fun j he => hs' (he ▸ hfin j)) hfy
      (fun he => hs' (he.symm ▸ hy)) hcycle (fun _ => ha)
      (fun h => by contradiction) (fun j => hdeg _ (hfin j)) (hdeg y hy) hp
  · obtain ⟨p,hp⟩ := via i
    exact short_tail_layout_sound G T B f s y false i p hf
      (fun j he => hs (he ▸ hfin j)) hfy
      (fun he => hs (he.symm ▸ hy)) hcycle
      (fun h => by contradiction) (fun _ => ⟨ha,hb⟩)
      (fun j => hdeg _ (hfin j)) (hdeg y hy) hp

/-- A single forbidden nonzero cyclic displacement bounds a neighbor
set by half the cycle. This is the analytic disjoint-translate argument. -/
theorem short_offset_half {c : Nat} (j : Fin c) (B : Finset (Fin c))
    (h : ∀ i ∈ B, cycleOffset i j ∉ B) :
    2*B.card ≤ c := by
  classical
  have he (i : Fin c) : cycleOffset i j = cycleShift j i := by
    apply Fin.ext
    unfold cycleOffset cycleShift
    change (i.val+j.val)%c =
      if j.val+i.val < c then j.val+i.val else j.val+i.val-c
    have hi := i.isLt
    have hj := j.isLt
    by_cases hh : j.val+i.val < c
    · rw [if_pos hh,Nat.mod_eq_of_lt (by omega : i.val+j.val < c)]
      omega
    · rw [if_neg hh]
      have hsum : i.val+j.val = (j.val+i.val-c)+c := by omega
      rw [hsum,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : j.val+i.val-c < c)]
  let D := B.image (cycleShift j)
  have hcard : D.card = B.card := Finset.card_image_of_injective _ (cycleShift_injective j)
  have hd : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact h i hi (by rwa [he])
  have hsum := Finset.card_union_add_card_inter B D
  have hi : B ∩ D = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd
  rw [hi,Finset.card_empty,hcard] at hsum
  have hcap := Finset.card_le_univ (B ∪ D)
  rw [Fintype.card_fin] at hcap
  omega

/-- For a tree with a short arm of length three, the tail placement
rules out any low vertex joining the cycle to its high complement.
The cyclic placement then bounds the full low-side degree, not just
its neighbors on the cycle. This is the manuscript's sharper bound. -/
theorem contains_of_short_arm_global_budget {k c : Nat}
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k))
    (L : Finset (Fin (2*k))) (A B : Finset (Fin k))
    (hL : L = high G k) (hcard : L.card = k) (f : Fin c → Fin (2*k))
    (hf : Function.Injective f) (hfin : ∀ i, f i ∈ L)
    (hcycle : ∀ u v, (pattern c (cycleEdges c)).Adj u v → G.Adj (f u) (f v))
    (hdeg : ∀ x ∈ L, (neighbors G x).card = k)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)
    (j : Fin c)
    (cyclic : ∀ i : Fin c, ∃ p, ShortBridgeLayout T A i j p)
    (tail : ∀ i : Fin c, ∃ p, ShortTailLayout T B false i p)
    (budget : 2*edgeCount (G.induce (L : Set (Fin (2*k)))) + k*max (c/2) (k-c) < k*k) :
    Contains G T := by
  classical
  by_contra hfree
  let C := Finset.univ.image f
  have hC : C ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfin i
  have hcc : C.card = c := by simp [C,Finset.card_image_of_injective _ hf]
  have hS : Lᶜ.card = k := by rw [Finset.card_compl,Fintype.card_fin,hcard]; omega
  have hd : ∀ x ∈ L, k ≤ (neighbors G x).card := fun x hx => le_of_eq (hdeg x hx).symm
  have hcap : ∀ s ∈ Lᶜ, cutDegree G L s ≤ max (c/2) (k-c) := by
    intro s hs
    have hsL := Finset.mem_compl.mp hs
    have hfs : ∀ i, f i ≠ s := fun i he => hsL (he ▸ hfin i)
    let N := Finset.univ.filter (fun i : Fin c => G.Adj s (f i))
    by_cases hN : N.Nonempty
    · obtain ⟨i,hi⟩ := hN
      have hiadj := (Finset.mem_filter.mp hi).2
      have hsub : neighbors G s ∩ L ⊆ C := by
        intro y hy
        obtain ⟨hyn,hyL⟩ := Finset.mem_inter.mp hy
        by_contra hyC
        have hfy : ∀ q, f q ≠ y := fun q he =>
          hyC (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,he⟩)
        obtain ⟨p,hp⟩ := tail i
        exact hfree (short_tail_layout_sound G T B f s y false i p hf hfs hfy
          (fun he => hsL (he.symm ▸ hyL)) hcycle (fun h => by contradiction)
          (fun _ => ⟨hiadj,(mem_neighbors_iff G s y).mp hyn⟩)
          (fun q => hd _ (hfin q)) (hd y hyL) hp)
      have havoid : ∀ q ∈ N, cycleOffset q j ∉ N := by
        intro q hq hq'
        obtain ⟨p,hp⟩ := cyclic q
        exact hfree (short_bridge_layout_sound G T A f s q j p hf hfs hcycle
          (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hq').2
          (fun q => hd _ (hfin q)) hp)
      have hhalf := short_offset_half j N havoid
      have hEq : N.image f = neighbors G s ∩ L := by
        ext v
        constructor
        · intro hv
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_inter.mpr ⟨(mem_neighbors_iff G s _).mpr
            (Finset.mem_filter.mp hq).2,hfin q⟩
        · intro hv
          obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp (hsub hv)
          exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,(mem_neighbors_iff G s _).mp (Finset.mem_inter.mp hv).1⟩,rfl⟩
      have hval : cutDegree G L s = N.card := by
        unfold cutDegree
        rw [← hEq,Finset.card_image_of_injective _ hf]
      rw [hval]
      exact (show N.card ≤ c/2 by omega).trans (le_max_left _ _)
    · have hsub : neighbors G s ∩ L ⊆ L \ C := by
        intro y hy
        obtain ⟨hyn,hyL⟩ := Finset.mem_inter.mp hy
        refine Finset.mem_sdiff.mpr ⟨hyL,?_⟩
        intro hyC
        obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hyC
        exact hN ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_neighbors_iff G s _).mp hyn⟩⟩
      have hh := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hC,hcard,hcc] at hh
      exact hh.trans (le_max_right _ _)
  have hupper := cutEdges_degree_upper G L Lᶜ (max (c/2) (k-c)) hcap
  rw [hS] at hupper
  have hcount := (normalized_edge_counts G L k hcard hdeg hind).1
  change 2*edgeCount (G.induce (L : Set (Fin (2*k)))) + cutEdges G L Lᶜ = k*k at hcount
  rw [Nat.mul_comm (max (c/2) (k-c)) k] at hupper
  omega

#print axioms short_tail_layout_sound
#print axioms proper_high_cycle_tail
#print axioms contains_of_proper_cycle_tail_layout
#print axioms short_offset_half
#print axioms contains_of_short_arm_global_budget
end Erdos580
