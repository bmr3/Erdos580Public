import Erdos580.PathCoreBridge
import Erdos580.GraphConnection
import Erdos580.Screening

namespace Erdos580
open GraphConnection Screening

/-- A labeled partial core on the disjoint union of two cliques.
The missing core vertex is not a parent of any omitted leaf.
No claim about the structure of extremal graphs is hidden here. -/
structure SplitCoreRow where
  A : Finset (Fin 13)
  v : Fin 13
  a : Fin 13
  b : Fin 13
  image : Array (Fin 13)

def SplitCoreRow.f (r : SplitCoreRow) (u : Fin 13) : Fin 13 :=
  r.image[u.val]?.getD 0

def SplitCoreOK (es : Edges) (r : SplitCoreRow) : Prop :=
  r.v ∉ r.A ∧ r.a ∈ r.A ∧ r.b ∈ r.A ∧
  (r.f r.a).val < 8 ∧ 8 ≤ (r.f r.b).val ∧
  (∀ u ∈ r.A, ∀ w ∈ r.A, r.f u = r.f w → u = w) ∧
  (∀ u ∈ r.A, ∀ w ∈ r.A, (pattern 13 es).Adj u w →
    ((r.f u).val < 8 ↔ (r.f w).val < 8)) ∧
  (∀ w, (pattern 13 es).Adj r.v w → w = r.a ∨ w = r.b) ∧
  (∀ w, w ∉ insert r.v r.A → ∃ p ∈ r.A, ∀ z, (pattern 13 es).Adj w z → z = p)

set_option synthInstance.maxSize 4096 in
instance splitCoreOKDecidable (es : Edges) (r : SplitCoreRow) :
    Decidable (SplitCoreOK es r) := by
  letI : DecidableRel (pattern 13 es).Adj := patternDecidable 13 es
  unfold SplitCoreOK
  infer_instance

/-- The extremal graph K8 disjoint K5 suffices to embed every target
with a checked split core. The host-side map is an actual partition
labeling, not an assumed embedding of a P9. -/
theorem splitCoreOK_sound (es : Edges) (r : SplitCoreRow)
    (hr : SplitCoreOK es r) (G : SimpleGraph (Fin 26))
    (L : Finset (Fin 26)) (e : Fin 13 ≃ (L : Set (Fin 26)))
    (hS : Lᶜ.card = 13)
    (hdeg : ∀ x ∈ L, 13 ≤ (neighbors G x).card)
    (hclique : ∀ u w : Fin 13, u ≠ w →
      (u.val < 8 ↔ w.val < 8) → G.Adj (e u).val (e w).val)
    (hcross : ∀ u w : Fin 13, u.val < 8 → 8 ≤ w.val →
      ¬ G.Adj (e u).val (e w).val) :
    Contains G (pattern 13 es) := by
  classical
  obtain ⟨hv,ha,hb,hleft,hright,hinj,hedges,hbridge,hleaves⟩ := hr
  let f : Fin 13 → Fin 26 := fun u => (e (r.f u)).val
  have hin : ∀ u ∈ r.A, f u ∈ L := fun u _ => (e (r.f u)).property
  have hinj' : Set.InjOn f (r.A : Set (Fin 13)) := by
    intro u hu w hw h
    exact hinj u hu w hw (e.injective (Subtype.ext h))
  have hedges' : ∀ u ∈ r.A, ∀ w ∈ r.A, (pattern 13 es).Adj u w →
      G.Adj (f u) (f w) := by
    intro u hu w hw h
    apply hclique
    · intro he
      exact h.ne (hinj u hu w hw he)
    · exact hedges u hu w hw h
  have cap_left (u : Fin 13) (hu : u.val < 8) :
      cutDegree G L (e u).val ≤ 7 := by
    let B : Finset (Fin 13) := (Finset.univ.filter (fun w : Fin 13 => w.val < 8)).erase u
    have hB : B.card = 7 := by
      let D : Finset (Fin 13) := Finset.univ.filter (fun w : Fin 13 => w.val < 8)
      have hc : D.card = 8 := by decide
      have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      change (D.erase u).card = 7
      rw [Finset.card_erase_of_mem huD,hc]
    have hsub : neighbors G (e u).val ∩ L ⊆ B.image (fun w => (e w).val) := by
      intro x hx
      obtain ⟨hn,hL⟩ := Finset.mem_inter.mp hx
      let w := e.symm ⟨x,hL⟩
      have he : (e w).val = x := congrArg Subtype.val (e.apply_symm_apply _)
      have hadj : G.Adj (e u).val (e w).val := by
        rw [he]
        exact (mem_neighbors_iff G _ _).mp hn
      have hwl : w.val < 8 := by
        by_contra h
        exact hcross u w hu (by omega) hadj
      have hne : w ≠ u := by
        intro h
        exact hadj.ne (congrArg (fun q : Fin 13 => (e q).val) h.symm)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr
        ⟨hne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwl⟩⟩,he⟩
    have h := Finset.card_le_card hsub
    have hcard : (B.image (fun w => (e w).val)).card ≤ B.card := Finset.card_image_le
    change (neighbors G (e u).val ∩ L).card ≤ 7
    omega
  have cap_right (u : Fin 13) (hu : 8 ≤ u.val) :
      cutDegree G L (e u).val ≤ 4 := by
    let B : Finset (Fin 13) := (Finset.univ.filter (fun w : Fin 13 => 8 ≤ w.val)).erase u
    have hB : B.card = 4 := by
      let D : Finset (Fin 13) := Finset.univ.filter (fun w : Fin 13 => 8 ≤ w.val)
      have hc : D.card = 5 := by decide
      have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      change (D.erase u).card = 4
      rw [Finset.card_erase_of_mem huD,hc]
    have hsub : neighbors G (e u).val ∩ L ⊆ B.image (fun w => (e w).val) := by
      intro x hx
      obtain ⟨hn,hL⟩ := Finset.mem_inter.mp hx
      let w := e.symm ⟨x,hL⟩
      have he : (e w).val = x := congrArg Subtype.val (e.apply_symm_apply _)
      have hadj : G.Adj (e u).val (e w).val := by
        rw [he]
        exact (mem_neighbors_iff G _ _).mp hn
      have hwr : 8 ≤ w.val := by
        by_contra h
        exact hcross w u (by omega) hu (G.symm hadj)
      have hne : w ≠ u := by
        intro h
        exact hadj.ne (congrArg (fun q : Fin 13 => (e q).val) h.symm)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr
        ⟨hne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwr⟩⟩,he⟩
    have h := Finset.card_le_card hsub
    have hcard : (B.image (fun w => (e w).val)).card ≤ B.card := Finset.card_image_le
    change (neighbors G (e u).val ∩ L).card ≤ 4
    omega
  have hbudget : cutDegree G L (f r.a) + cutDegree G L (f r.b) < 13 := by
    have h1 := cap_left (r.f r.a) hleft
    have h2 := cap_right (r.f r.b) hright
    change cutDegree G L (e (r.f r.a)).val + cutDegree G L (e (r.f r.b)).val < 13
    omega
  exact contains_of_core_bridge G (pattern 13 es) L 13 r.A r.v r.a r.b f
    hS (by simp) hdeg hv ha hb hin hinj' hedges' hbridge hleaves hbudget

#print axioms splitCoreOK_sound
end Erdos580
