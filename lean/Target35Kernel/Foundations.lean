import Lean

namespace Erdos580.Target35Kernel

/-- A neighborhood is represented extensionally; no machine-word arithmetic
    or native evaluation is needed in the soundness lemmas. -/
def Mask (α : Type) := α → Prop

def Included {α : Type} (A B : Mask α) : Prop :=
  ∀ x, A x → B x

/-- Each pair of requirements must be justified by an embedding witness
    in the graph layer. This definition only handles the logical layer. -/
def Compatible {α : Type} (rules : List (Mask α × Mask α))
    (N M : Mask α) : Prop :=
  ∀ p ∈ rules, ¬ (Included p.1 N ∧ Included p.2 M)

theorem included_trans {α : Type} {A B C : Mask α}
    (hAB : Included A B) (hBC : Included B C) :
    Included A C := by
  intro x hx
  exact hBC x (hAB x hx)

/-- Compatibility is downward closed in both neighborhoods. -/
theorem compatible_mono {α : Type} {rules : List (Mask α × Mask α)}
    {N₁ N₂ M₁ M₂ : Mask α}
    (hN : Included N₁ N₂) (hM : Included M₁ M₂)
    (h : Compatible rules N₂ M₂) : Compatible rules N₁ M₁ := by
  intro p hp hw
  exact h p hp ⟨included_trans hw.1 hN, included_trans hw.2 hM⟩

/-- Integer degree aggregation, using only induction and checked arithmetic. -/
theorem sum_le_length_mul (xs : List Nat) (D : Nat)
    (h : ∀ x ∈ xs, x ≤ D) : xs.sum ≤ xs.length * D := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha : a ≤ D := h a (by simp)
    have ht : ∀ x ∈ xs, x ≤ D := by
      intro x hx
      exact h x (by simp [hx])
    have hi := ih ht
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The terminal degree inequality for a Hamiltonian profile certificate.
    The graph layer must establish htotal and hbound; no graph fact is assumed
    as an axiom. The additive formulation avoids truncated subtraction. -/
theorem degree_certificate_sound (k m d D : Nat) (xs : List Nat)
    (hlen : xs.length = k - 1)
    (htotal : 2 * m + d + xs.sum = k * k)
    (hbound : ∀ x ∈ xs, x ≤ D)
    (hcert : 2 * m + d + (k - 1) * D < k * k) : False := by
  have hs := sum_le_length_mul xs D hbound
  rw [hlen] at hs
  omega

-- Small smoke test, using only kernel-checked reduction.
example : (2 * 63 + 12 + 16 * 9 : Nat) < 17 * 17 := by decide

#print axioms included_trans
#print axioms compatible_mono
#print axioms sum_le_length_mul
#print axioms degree_certificate_sound


/-- Two independent omitted vertices, represented by the Bool summand.
The other summand includes all placed core vertices and reserved leaves. -/
def stitch {α V : Type} (f : α → V) (s t : V) : Sum Bool α → V
  | .inl false => s
  | .inl true => t
  | .inr a => f a

theorem stitch_injective {α V : Type} (f : α → V) (s t : V)
    (hf : ∀ a b, f a = f b → a = b)
    (hst : s ≠ t) (hs : ∀ a, f a ≠ s) (ht : ∀ a, f a ≠ t) :
    ∀ x y, stitch f s t x = stitch f s t y → x = y := by
  intro x y h
  cases x with
  | inl b =>
    cases y with
    | inl c =>
      cases b <;> cases c
      · rfl
      · exact False.elim (hst h)
      · exact False.elim (hst h.symm)
      · rfl
    | inr a =>
      cases b
      · exact False.elim (hs a h.symm)
      · exact False.elim (ht a h.symm)
  | inr a =>
    cases y with
    | inl b =>
      cases b
      · exact False.elim (hs a h)
      · exact False.elim (ht a h)
    | inr b =>
      have hab := hf a b h
      cases hab
      rfl

/-- Required neighbors include the images of every adjacent placed
vertex (including any leaves already reserved). -/
def required {α V : Type} (T : Sum Bool α → Sum Bool α → Prop)
    (f : α → V) (b : Bool) : Mask V :=
  fun w => ∃ a, T (.inl b) (.inr a) ∧ f a = w

theorem stitch_adj {α V : Type}
    (T : Sum Bool α → Sum Bool α → Prop) (G : V → V → Prop)
    (f : α → V) (s t : V)
    (hT : ∀ x y, T x y → T y x) (hG : ∀ x y, G x y → G y x)
    (hind : ∀ a b : Bool, ¬ T (.inl a) (.inl b))
    (hin : ∀ a b, T (.inr a) (.inr b) → G (f a) (f b))
    (hS : Included (required T f false) (G s))
    (hU : Included (required T f true) (G t)) :
    ∀ x y, T x y → G (stitch f s t x) (stitch f s t y) := by
  intro x y hxy
  cases x with
  | inl b =>
    cases y with
    | inl c => exact False.elim (hind b c hxy)
    | inr a =>
      cases b
      · exact hS (f a) ⟨a, hxy, rfl⟩
      · exact hU (f a) ⟨a, hxy, rfl⟩
  | inr a =>
    cases y with
    | inl b =>
      cases b
      · exact hG _ _ (hS (f a) ⟨a, hT _ _ hxy, rfl⟩)
      · exact hG _ _ (hU (f a) ⟨a, hT _ _ hxy, rfl⟩)
    | inr b => exact hin a b hxy

/-- The graph-level rule: a certified partial embedding produces an
incompatible pair of neighborhood requirements in any host avoiding
the placed pattern. No claim about completing other leaves is implicit. -/
theorem pair_rule_sound {α V : Type}
    (T : Sum Bool α → Sum Bool α → Prop) (G : V → V → Prop)
    (f : α → V) (s t : V)
    (hT : ∀ x y, T x y → T y x) (hG : ∀ x y, G x y → G y x)
    (hind : ∀ a b : Bool, ¬ T (.inl a) (.inl b))
    (hin : ∀ a b, T (.inr a) (.inr b) → G (f a) (f b))
    (hf : ∀ a b, f a = f b → a = b)
    (hst : s ≠ t) (hs : ∀ a, f a ≠ s) (ht : ∀ a, f a ≠ t)
    (hfree : ¬ ∃ g : Sum Bool α → V,
      (∀ x y, g x = g y → x = y) ∧ (∀ x y, T x y → G (g x) (g y))) :
    ¬ (Included (required T f false) (G s) ∧
       Included (required T f true) (G t)) := by
  intro h
  apply hfree
  exact ⟨stitch f s t, stitch_injective f s t hf hst hs ht,
    stitch_adj T G f s t hT hG hind hin h.1 h.2⟩

/-- Any finite list of independently justified rules is compatible
with the neighborhoods of a counterexample. -/
theorem rules_sound {α : Type} (rules : List (Mask α × Mask α))
    (N M : Mask α)
    (h : ∀ p ∈ rules, (Included p.1 N ∧ Included p.2 M) → False) :
    Compatible rules N M := by
  intro p hp
  exact h p hp

/-- Concrete list masks: the external generator is not trusted. -/
def listIncluded (xs ys : List Nat) : Bool :=
  xs.all (fun x => decide (x ∈ ys))

theorem listIncluded_sound (xs ys : List Nat)
    (h : listIncluded xs ys = true) : ∀ x ∈ xs, x ∈ ys := by
  simpa [listIncluded, List.all_eq_true] using h

theorem listIncluded_complete (xs ys : List Nat)
    (h : ∀ x ∈ xs, x ∈ ys) : listIncluded xs ys = true := by
  simpa [listIncluded, List.all_eq_true] using h

theorem mask_positive_test : listIncluded [1, 4, 7] [0, 1, 4, 6, 7] = true := by decide
theorem mask_negative_test : listIncluded [1, 5, 7] [0, 1, 4, 6, 7] = false := by decide

#print axioms stitch_injective
#print axioms stitch_adj
#print axioms pair_rule_sound
#print axioms rules_sound
#print axioms listIncluded_sound
#print axioms listIncluded_complete
#print axioms mask_positive_test
#print axioms mask_negative_test

end Erdos580.Target35Kernel
