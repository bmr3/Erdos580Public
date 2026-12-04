import Mathlib

/-! Partial formalization. The graph conjecture is a definition, not a proved theorem. -/
namespace Erdos580
open Finset

def Contains {V W : Type*} (G : SimpleGraph V) (T : SimpleGraph W) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ ⦃u v⦄, T.Adj u v → G.Adj (f u) (f v)

noncomputable def neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => G.Adj v w)

noncomputable def high {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => k ≤ (neighbors G v).card)

def Statement (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (n+1)/2 ≤ (high G ((n+1)/2)).card →
    ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → ∀ T : SimpleGraph (Fin k),
      T.IsTree → Contains G T

def Target27 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 27 → Statement n

theorem free_neighbor {α : Type*} [DecidableEq α] (N U : Finset α)
    (h : U.card < N.card) : ∃ x ∈ N, x ∉ U := by
  by_contra hn
  have hsub : N ⊆ U := by
    intro x hx
    by_contra hxu
    exact hn ⟨x,hx,hxu⟩
  exact (not_le_of_gt h) (Finset.card_le_card hsub)

theorem common_neighbor {α : Type*} [DecidableEq α]
    (A B S : Finset α) (ha : A ⊆ S) (hb : B ⊆ S)
    (h : S.card < A.card + B.card) : ∃ x, x ∈ A ∧ x ∈ B := by
  have hu : A ∪ B ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ha hx
    · exact hb hx
  have hcard := Finset.card_le_card hu
  have hsum := Finset.card_union_add_card_inter A B
  have hp : 0 < (A ∩ B).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
  exact ⟨x, Finset.mem_inter.mp hx⟩

theorem split_count (k m E edges : ℕ)
    (h₁ : 2*m + E = k*k) (h₂ : edges = m+E) :
    E = k*k-2*m ∧ edges = k*k-m := by omega

theorem lower_m (k m edges : ℕ)
    (hcount : 2*m+2*edges = 2*(k*k))
    (hstrict : 2*edges+4*k < 2*(k*k)) : 2*k+1 ≤ m := by omega

theorem balanced12 (E g : ℕ) (h : 74 ≤ E)
    (h₁ : E ≤ 60+2*g) (h₂ : E+2*g ≤ 87) : False := by omega

theorem spider_outside (c : ℕ) (hc : 9 ≤ c ∧ c ≤ 11) :
    13 < (13-c)*((c+1)/2+1) ∧
    13 < (c+1)/2+1+c+1 ∧ 7 ≤ 2*(c+1)-13 := by
  rcases hc with ⟨hlo,hhi⟩
  interval_cases c <;> decide

theorem spider_long (c m E : ℕ) (hc : 12 ≤ c) (hm : m ≤ 51)
    (h₁ : 13*c ≤ E+2*m) (h₂ : E ≤ 52) : False := by omega

theorem bridge_degree (k dx dy sx sy : ℕ)
    (hx : dx+sx=k) (hy : dy+sy=k) (h : dx+dy<k) : k<sx+sy := by omega

end Erdos580
