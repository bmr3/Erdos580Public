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

end Erdos580.Target35Kernel
