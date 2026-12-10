import Target35Kernel.LocalOrbitCoverage

namespace Erdos580.Target35Kernel

/-- Assemble proofs indexed by a literal list without trusting a search. -/
theorem forall_mem_cons17 {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (hs : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with he | he
  · subst x
    exact ha
  · exact hs x he

#print axioms forall_mem_cons17

end Erdos580.Target35Kernel
