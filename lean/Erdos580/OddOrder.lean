import Erdos580.Basic
namespace Erdos580

/-- Removing the last vertex decreases a finite cardinality by at most one. -/
theorem card_delete_last {n : Nat} (A : Finset (Fin (n+1))) (B : Finset (Fin n))
    (h : ∀ i : Fin n, i.castSucc ∈ A → i ∈ B) :
    A.card ≤ B.card + 1 := by
  classical
  have hs : A ⊆ insert (Fin.last n) (B.map Fin.castSuccEmb) := by
    intro x hx
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_map.mpr ⟨i, h i hx, rfl⟩
    · exact Finset.mem_insert_self _ _
  calc
    A.card ≤ (insert (Fin.last n) (B.map Fin.castSuccEmb)).card := Finset.card_le_card hs
    _ ≤ (B.map Fin.castSuccEmb).card + 1 := Finset.card_insert_le _ _
    _ = B.card + 1 := by simp

theorem degree_delete_last {n : Nat} (G : SimpleGraph (Fin (n+1))) (v : Fin n) :
    (neighbors G v.castSucc).card ≤
      (neighbors (G.comap Fin.castSucc) v).card + 1 := by
  classical
  apply card_delete_last
  intro i hi
  simpa [neighbors] using hi

theorem high_delete_last {n k : Nat} (G : SimpleGraph (Fin (n+1))) :
    (high G (k+1)).card ≤ (high (G.comap Fin.castSucc) k).card + 1 := by
  classical
  apply card_delete_last
  intro i hi
  have hd : k+1 ≤ (neighbors G i.castSucc).card := by
    simpa [high] using hi
  have h := degree_delete_last G i
  have hk : k ≤ (neighbors (G.comap Fin.castSucc) i).card := by omega
  simpa [high] using hk

/-- The vertex version at order 2k implies the version at order 2k+1. -/
theorem odd_of_even (k : Nat) (heven : Statement (2*k)) :
    Statement (2*k+1) := by
  classical
  intro G hG t ht htn T hT
  let H : SimpleGraph (Fin (2*k)) := G.comap Fin.castSucc
  have hhigh : k+1 ≤ (high G (k+1)).card := by
    have heq : (2*k+1+1)/2 = k+1 := by omega
    simpa only [heq] using hG
  have hdel := high_delete_last (k := k) G
  have hH : k ≤ (high H k).card := by
    change k ≤ (high (G.comap Fin.castSucc) k).card
    omega
  have hH' : (2*k+1)/2 ≤ (high H ((2*k+1)/2)).card := by
    have heq : (2*k+1)/2 = k := by omega
    simpa only [heq] using hH
  have ht' : t ≤ (2*k)/2 := by omega
  obtain ⟨f, hf, ha⟩ := heven H hH' t ht ht' T hT
  refine ⟨Fin.castSucc ∘ f, (Fin.castSucc_injective _).comp hf, ?_⟩
  intro u v huv
  exact ha huv

theorem statement_one : Statement 1 := by
  intro G hG t ht htn
  omega

/-- Explicit remaining obligations; this is not a proof of Target27. -/
def EvenOrders27 : Prop := ∀ k : Nat, 1 ≤ k → k ≤ 13 → Statement (2*k)

theorem target27_of_even (h : EvenOrders27) : Target27 := by
  intro n hn hlo
  by_cases h1 : n = 1
  · subst n
    exact statement_one
  have hk1 : 1 ≤ n/2 := by omega
  have hk2 : n/2 ≤ 13 := by omega
  by_cases he : n % 2 = 0
  · have heq : n = 2*(n/2) := by omega
    have hh := h (n/2) hk1 hk2
    exact heq ▸ hh
  · have heq : n = 2*(n/2)+1 := by omega
    have hh := odd_of_even (n/2) (h (n/2) hk1 hk2)
    exact heq ▸ hh

#print axioms odd_of_even
#print axioms target27_of_even
end Erdos580
