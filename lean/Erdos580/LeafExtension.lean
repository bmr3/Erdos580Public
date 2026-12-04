import Erdos580.Normalization
import Erdos580.OddOrder

namespace Erdos580

/-- A partial embedding with all yet-unembedded vertices attached to an
already embedded parent of sufficiently high degree. -/
structure LeafState {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (f : W → V) : Prop where
  inj : Set.InjOn f (A : Set W)
  edges : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v → G.Adj (f u) (f v)
  parents : ∀ x, x ∉ A → ∃ p ∈ A,
    (∀ y, T.Adj x y → y=p) ∧ Fintype.card W ≤ (neighbors G (f p)).card

/-- Greedily restore every omitted leaf. No induced-subgraph assumption is used. -/
theorem restore_leaves {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (f : W → V) (hstate : LeafState G T A f) : Contains G T := by
  classical
  have go : ∀ n : Nat, ∀ (B : Finset W) (g : W → V),
      Fintype.card W - B.card = n → LeafState G T B g → Contains G T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B g hn hb
      by_cases hfull : ∀ x : W, x ∈ B
      · refine ⟨g, ?_, ?_⟩
        · intro u v huv
          exact hb.inj (hfull u) (hfull v) huv
        · intro u v huv
          exact hb.edges u (hfull u) v (hfull v) huv
      push_neg at hfull
      obtain ⟨x,hx⟩ := hfull
      obtain ⟨p,hp,hunique,hdeg⟩ := hb.parents x hx
      have hsmall : B.card < Fintype.card W := by
        have hcard := Finset.card_le_univ (s := insert x B)
        rw [Finset.card_insert_of_notMem hx] at hcard
        omega
      let U : Finset V := B.image g
      have hU : U.card ≤ B.card := Finset.card_image_le
      obtain ⟨z,hz,hzfree⟩ := free_neighbor (neighbors G (g p)) U (by omega)
      have hzadj := (mem_neighbors_iff G (g p) z).mp hz
      let g' : W → V := Function.update g x z
      have gx : g' x = z := by simp [g']
      have gB : ∀ u ∈ B, g' u = g u := by
        intro u hu
        have hne : u ≠ x := fun h => hx (h ▸ hu)
        simp [g', Function.update_of_ne hne]
      have hb' : LeafState G T (insert x B) g' := by
        constructor
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huB
          · rcases Finset.mem_insert.mp hv with rfl | hvB
            · rfl
            · have he : z = g v := by simpa only [gx, gB v hvB] using huv
              exact False.elim (hzfree (Finset.mem_image.mpr ⟨v,hvB,he.symm⟩))
          · rcases Finset.mem_insert.mp hv with rfl | hvB
            · have he : g u = z := by simpa only [gx, gB u huB] using huv
              exact False.elim (hzfree (Finset.mem_image.mpr ⟨u,huB,he⟩))
            · apply hb.inj huB hvB
              simpa only [gB u huB, gB v hvB] using huv
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huB
          · rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact False.elim (huv.ne rfl)
            · have he := hunique v huv
              subst v
              rw [gx,gB p hp]
              exact G.symm hzadj
          · rcases Finset.mem_insert.mp hv with rfl | hvB
            · have he := hunique u (T.symm huv)
              subst u
              rw [gx,gB p hp]
              exact hzadj
            · rw [gB u huB,gB v hvB]
              exact hb.edges u huB v hvB huv
        · intro y hy
          have hyB : y ∉ B := fun h => hy (Finset.mem_insert_of_mem h)
          obtain ⟨q,hq,hu,hd⟩ := hb.parents y hyB
          refine ⟨q,Finset.mem_insert_of_mem hq,hu,?_⟩
          rw [gB q hq]
          exact hd
      have hlt : Fintype.card W - (insert x B).card < n := by
        rw [Finset.card_insert_of_notMem hx]
        omega
      exact ih _ hlt (insert x B) g' rfl hb'
  exact go _ A f rfl hstate

/-- The even-order statement restricted to the normalized graph family. -/
def NormalizedStatement (k : Nat) : Prop :=
  ∀ G : SimpleGraph (Fin (2*k)),
    (high G k).card = k →
    (∀ x ∈ high G k, (neighbors G x).card = k) →
    (∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y) →
    ∀ t : Nat, 1 ≤ t → t ≤ k → ∀ T : SimpleGraph (Fin t),
      T.IsTree → Contains G T

theorem even_of_normalized (k : Nat) (hk : 0 < k)
    (h : NormalizedStatement k) : Statement (2*k) := by
  classical
  intro G hG t ht htn T hT
  have he : (2*k+1)/2 = k := by omega
  have hhigh : k ≤ (high G k).card := by simpa only [he] using hG
  have htt : t ≤ k := by omega
  by_contra hnot
  obtain ⟨H,hHG,habsent,hcard,hdegrees,hind⟩ :=
    normalize_counterexample G k t hk htt T hhigh hnot
  exact habsent (h H hcard hdegrees hind t ht htt T hT)

def NormalizedEvenOrders27 : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ 13 → NormalizedStatement k

theorem target27_of_normalized (h : NormalizedEvenOrders27) : Target27 := by
  apply target27_of_even
  intro k h₁ h₂
  exact even_of_normalized k h₁ (h k h₁ h₂)

#print axioms restore_leaves
#print axioms even_of_normalized
#print axioms target27_of_normalized
end Erdos580
