import GeneratedJoined17.Assembly
import Target35Kernel.HamiltonianBridge

namespace Erdos580.Target35Kernel
open Erdos580

/-- The original labeled tree 13970 embeds in every normalized host
with a Hamiltonian high side and at most 84 internal edges.
No hypothesis about mask tables, witnesses or the search remains. -/
theorem real13970_hamiltonian_embedding
    (G : SimpleGraph (Fin 34)) (L : Finset (Fin 34))
    (lab : Fin 17 → Fin 34)
    (hL : L.card = 17)
    (hi : Function.Injective lab)
    (hcover : ∀ x, x ∈ L ↔ ∃ a, lab a = x)
    (hdeg : ∀ x ∈ L, (neighbors G x).card = 17)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)
    (hcycle : ∀ a b, cycle17 a b = true → G.Adj (lab a) (lab b))
    (hm : edgeCount (G.induce (L : Set (Fin 34))) ≤ 84) :
    ∃ g : Fin 17 → Fin 34, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G.Adj (g a) (g b)) := by
  classical
  by_contra hfree
  exact graph_real13970_all_reference_exclusion all_low_refs13970 G L lab
    hL hi hcover hdeg hind hcycle hm hfree

#print axioms all_low_refs13970
#print axioms real13970_hamiltonian_embedding

end Erdos580.Target35Kernel
