import Erdos580.BlockArithmetic
import Erdos580.CircumferenceWoodall

namespace Erdos580.Target35Kernel

/-- All entries are explicit finite Bellman potentials. The table is not
trusted: every recurrence inequality is proved in the kernel. -/
def blockBudgetRow17 : Nat → List Nat
  | 4 => [0,1,3,6,7,9,12,13,15,18,19,21,24,25,27,30,31]
  | 5 => [0,1,3,6,10,11,13,16,20,21,23,26,30,31,33,36,40]
  | 6 => [0,1,3,6,10,15,16,18,21,25,30,31,33,36,40,45,46]
  | 7 => [0,1,3,6,10,15,21,22,24,27,31,36,42,43,45,48,52]
  | 8 => [0,1,3,6,10,15,21,28,29,31,34,38,43,49,56,57,59]
  | 9 => [0,1,3,6,10,15,21,28,36,37,39,42,46,51,57,64,72]
  | 10 => [0,1,3,6,10,15,21,28,36,45,46,48,51,55,60,66,73]
  | 11 => [0,1,3,6,10,15,21,28,36,45,55,56,58,61,65,70,76]
  | 12 => [0,1,3,6,10,15,21,28,36,45,55,66,67,69,72,76,81]
  | 13 => [0,1,3,6,10,15,21,28,36,45,55,66,78,79,81,84,88]
  | 14 => [0,1,3,6,10,15,21,28,36,45,55,66,78,91,92,94,97]
  | 15 => [0,1,3,6,10,15,21,28,36,45,55,66,78,91,105,106,108]
  | 16 => [0,1,3,6,10,15,21,28,36,45,55,66,78,91,105,120,121]
  | 17 => [0,1,3,6,10,15,21,28,36,45,55,66,78,91,105,120,136]
  | _ => []

def blockBudget17 (c b : Nat) : Nat :=
  (blockBudgetRow17 c)[b]?.getD 0

def checkBlockBudget17 (c : Nat) : Bool :=
  (List.range 17).all fun b => (List.range 17).all fun w =>
    decide (0 < w → w ≤ b →
      blockUpper (c+1) w + blockBudget17 c (b-w) ≤ blockBudget17 c b)

theorem blockBudgetRow4_ok : checkBlockBudget17 4 = true := by decide +kernel
theorem blockBudgetRow5_ok : checkBlockBudget17 5 = true := by decide +kernel
theorem blockBudgetRow6_ok : checkBlockBudget17 6 = true := by decide +kernel
theorem blockBudgetRow7_ok : checkBlockBudget17 7 = true := by decide +kernel
theorem blockBudgetRow8_ok : checkBlockBudget17 8 = true := by decide +kernel
theorem blockBudgetRow9_ok : checkBlockBudget17 9 = true := by decide +kernel
theorem blockBudgetRow10_ok : checkBlockBudget17 10 = true := by decide +kernel
theorem blockBudgetRow11_ok : checkBlockBudget17 11 = true := by decide +kernel
theorem blockBudgetRow12_ok : checkBlockBudget17 12 = true := by decide +kernel
theorem blockBudgetRow13_ok : checkBlockBudget17 13 = true := by decide +kernel
theorem blockBudgetRow14_ok : checkBlockBudget17 14 = true := by decide +kernel
theorem blockBudgetRow15_ok : checkBlockBudget17 15 = true := by decide +kernel
theorem blockBudgetRow16_ok : checkBlockBudget17 16 = true := by decide +kernel
theorem blockBudgetRow17_ok : checkBlockBudget17 17 = true := by decide +kernel

theorem blockBudget17_checked (c : Nat) (hl : 4 ≤ c) (hu : c ≤ 17) :
    checkBlockBudget17 c = true := by
  have hc : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blockBudgetRow4_ok
  · exact blockBudgetRow5_ok
  · exact blockBudgetRow6_ok
  · exact blockBudgetRow7_ok
  · exact blockBudgetRow8_ok
  · exact blockBudgetRow9_ok
  · exact blockBudgetRow10_ok
  · exact blockBudgetRow11_ok
  · exact blockBudgetRow12_ok
  · exact blockBudgetRow13_ok
  · exact blockBudgetRow14_ok
  · exact blockBudgetRow15_ok
  · exact blockBudgetRow16_ok
  · exact blockBudgetRow17_ok

/-- Any list of block weights satisfying the Kopylov bound is controlled
by the small finite potential, with no enumeration of ordered compositions. -/
theorem block_budget_list_sound (c : Nat) (B : Nat → Nat)
    (hstep : ∀ b w : Nat, b ≤ 16 → 0 < w → w ≤ b →
      blockUpper (c+1) w + B (b-w) ≤ B b)
    (ws : List Nat) (b : Nat) (hb : b ≤ 16)
    (hsum : ws.sum ≤ b) (hpos : ∀ w ∈ ws, 0 < w) :
    blockTotal (c+1) ws ≤ B b := by
  induction ws generalizing b with
  | nil => simp [blockTotal]
  | cons w ws ih =>
    have hw := hpos w (by simp)
    have htail := hsum
    simp only [List.sum_cons] at htail
    have hwb : w ≤ b := by omega
    have hrest : ws.sum ≤ b-w := by omega
    have hle := ih (b-w) (by omega) hrest (fun x hx => hpos x (by simp [hx]))
    have hnext := hstep b w hb hw hwb
    change blockUpper (c+1) w + blockTotal (c+1) ws ≤ B b
    omega

theorem block_budget17_sound (k c m : Nat) (hk : k ≤ 17)
    (hc : 4 ≤ c) (hck : c ≤ 17) (ws : List Nat)
    (hpos : ∀ w ∈ ws, 0 < w) (hsum : ws.sum ≤ k-1)
    (hm : m ≤ blockTotal (c+1) ws) :
    m ≤ blockBudget17 c (k-1) := by
  have hcheck := blockBudget17_checked c hc hck
  have hstep (b w : Nat) (hb : b ≤ 16) (hw : 0 < w) (hwb : w ≤ b) :
      blockUpper (c+1) w + blockBudget17 c (b-w) ≤ blockBudget17 c b := by
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hcheck b
      (List.mem_range.mpr (by omega))) w (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true hh) hw hwb
  exact hm.trans (block_budget_list_sound c (blockBudget17 c) hstep ws (k-1)
    (by omega) hsum hpos)

/-- An actual graph, not a proposed decomposition. This bound is fully
deductive, using the formal Erdős–Gallai theorem already in the repository. -/
theorem high_circumference_edge_bound (k : Nat) (hk : 0 < k)
    (G : SimpleGraph (Fin (2*k))) (L : Finset (Fin (2*k)))
    (hL : L.card = k) (c : Nat)
    (hfree : CircumferenceLE (G.induce (L : Set (Fin (2*k)))) c) :
    2 * edgeCount (G.induce (L : Set (Fin (2*k)))) ≤ c * (k-1) := by
  let H := G.induce (L : Set (Fin (2*k)))
  have hn : Fintype.card (L : Set (Fin (2*k))) = k :=
    (Fintype.card_coe L).trans hL
  by_contra h
  have hm : c * (Fintype.card (L : Set (Fin (2*k)))-1) < 2*edgeCount H := by
    rw [hn]
    exact Nat.lt_of_not_ge h
  obtain ⟨r,hr,p,hcr,hp⟩ := long_cycle_of_dense H c (by rw [hn]; exact hk) hm
  exact hfree r hr hcr ⟨p,hp⟩

/-- Four entire short-circumference regions for order 17.
No Kopylov hypothesis, tree classifier or computational witness is used. -/
theorem high17_short_regions (G : SimpleGraph (Fin 34)) (L : Finset (Fin 34))
    (hL : L.card = 17) (c m : Nat)
    (hm : edgeCount (G.induce (L : Set (Fin 34))) = m)
    (hfree : CircumferenceLE (G.induce (L : Set (Fin 34))) c)
    (hregion : (c ≤ 7 ∧ 63 ≤ m) ∨ (c ≤ 8 ∧ 65 ≤ m) ∨
      (c ≤ 9 ∧ 73 ≤ m) ∨ (c ≤ 10 ∧ 81 ≤ m)) : False := by
  have h := high_circumference_edge_bound 17 (by decide) G L hL c hfree
  rw [hm] at h
  rcases hregion with h' | h' | h' | h' <;> omega

#print axioms blockBudgetRow4_ok
#print axioms blockBudgetRow5_ok
#print axioms blockBudgetRow6_ok
#print axioms blockBudgetRow7_ok
#print axioms blockBudgetRow8_ok
#print axioms blockBudgetRow9_ok
#print axioms blockBudgetRow10_ok
#print axioms blockBudgetRow11_ok
#print axioms blockBudgetRow12_ok
#print axioms blockBudgetRow13_ok
#print axioms blockBudgetRow14_ok
#print axioms blockBudgetRow15_ok
#print axioms blockBudgetRow16_ok
#print axioms blockBudgetRow17_ok
#print axioms blockBudget17_checked
#print axioms block_budget_list_sound
#print axioms block_budget17_sound
#print axioms high_circumference_edge_bound
#print axioms high17_short_regions

end Erdos580.Target35Kernel
