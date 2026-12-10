import Erdos580.EdgeCounts
import Erdos580.BlockArithmetic

namespace Erdos580.Target35Kernel
open Erdos580
open scoped BigOperators

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding one vertex adds exactly the edges incident with it in the new set. -/
theorem induced_insert_edges (G : SimpleGraph V) (A : Finset V) (x : V)
    (hx : x ∉ A) :
    edgeCount (G.induce (↑(insert x A) : Set V)) =
      edgeCount (G.induce (↑A : Set V)) + cutDegree G A x := by
  classical
  have hcut (y : V) : cutDegree G (insert x A) y =
      (if G.Adj y x then 1 else 0) + cutDegree G A y := by
    simp only [cutDegree_eq_sum, Finset.sum_insert hx]
  have hself : cutDegree G (insert x A) x = cutDegree G A x := by
    rw [hcut]
    simp
  have hcross := cutSum_symm G A ({x} : Finset V)
  simp only [Finset.sum_singleton] at hcross
  have hsingle (y : V) : cutDegree G ({x} : Finset V) y =
      (if G.Adj y x then 1 else 0) := by
    calc
      cutDegree G ({x} : Finset V) y =
          ∑ z ∈ ({x} : Finset V), if G.Adj y z then (1 : Nat) else 0 :=
        cutDegree_eq_sum G {x} y
      _ = _ := by simp only [Finset.sum_singleton]
  simp only [hsingle] at hcross
  have hsum : (∑ y ∈ A, cutDegree G (insert x A) y) =
      cutDegree G A x + ∑ y ∈ A, cutDegree G A y := by
    simp only [hcut, Finset.sum_add_distrib, hcross]
  have hbig := internal_degree_sum G (insert x A)
  have hsmall := internal_degree_sum G A
  rw [Finset.sum_insert hx, hself, hsum] at hbig
  omega

/-- A deletion sequence with a bound on each deleted vertex's remaining degree. -/
inductive Peels (G : SimpleGraph V) (d : Nat) : Finset V → Finset V → Prop
  | stop (A : Finset V) : Peels G d A A
  | step {A B : Finset V} (x : V) (hx : x ∉ A)
      (hd : cutDegree G A x ≤ d) (h : Peels G d A B) :
      Peels G d (insert x A) B

theorem peels_edge_budget (G : SimpleGraph V) (d : Nat)
    {A B : Finset V} (h : Peels G d A B) :
    B.card ≤ A.card ∧
      edgeCount (G.induce (↑A : Set V)) ≤
        edgeCount (G.induce (↑B : Set V)) + d * (A.card-B.card) := by
  induction h with
  | stop A => simp
  | @step A B x hx hd h ih =>
    have hcard : (insert x A).card = A.card+1 := Finset.card_insert_of_notMem hx
    have hdiff : (insert x A).card-B.card = (A.card-B.card)+1 := by
      have hb := ih.1
      omega
    refine ⟨by have hb := ih.1; omega, ?_⟩
    rw [induced_insert_edges G A x hx, hdiff, Nat.mul_succ]
    have hb := ih.2
    omega

/-- Stop a deletion sequence at any intermediate order. -/
theorem peels_prefix (G : SimpleGraph V) (d : Nat)
    {A B : Finset V} (h : Peels G d A B) :
    ∀ r : Nat, B.card ≤ r → r ≤ A.card →
      ∃ C : Finset V, C.card = r ∧ Peels G d A C := by
  induction h with
  | stop A =>
    intro r hl hu
    exact ⟨A, by omega, Peels.stop A⟩
  | @step A B x hx hd h ih =>
    intro r hl hu
    by_cases he : r = (insert x A).card
    · exact ⟨insert x A, he.symm, Peels.stop _⟩
    · have hcard : (insert x A).card = A.card+1 := Finset.card_insert_of_notMem hx
      have hu' : r ≤ A.card := by omega
      obtain ⟨C, hc, hC⟩ := ih r hl hu'
      exact ⟨C, hc, Peels.step x hx hd hC⟩

theorem induced_clique_cap (G : SimpleGraph V) (A : Finset V) :
    edgeCount (G.induce (↑A : Set V)) ≤ A.card*(A.card-1)/2 := by
  classical
  have hdeg (x : V) (hx : x ∈ A) : cutDegree G A x ≤ A.card-1 := by
    unfold cutDegree
    have hsub : neighbors G x ∩ A ⊆ A.erase x := by
      intro y hy
      obtain ⟨hN,hA⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_erase.mpr ⟨?_,hA⟩
      intro he
      subst y
      exact G.irrefl ((mem_neighbors_iff G x x).mp hN)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at hle
    exact hle
  have hsum : (∑ x ∈ A, cutDegree G A x) ≤ A.card*(A.card-1) := by
    calc
      _ ≤ ∑ x ∈ A, (A.card-1) := Finset.sum_le_sum hdeg
      _ = _ := by simp [Nat.mul_comm]
  rw [internal_degree_sum] at hsum
  omega

theorem peels_clique_budget (G : SimpleGraph V) (d : Nat)
    {A B : Finset V} (h : Peels G d A B) :
    edgeCount (G.induce (↑A : Set V)) ≤
      B.card*(B.card-1)/2 + d*(A.card-B.card) := by
  have h1 := (peels_edge_budget G d h).2
  have h2 := induced_clique_cap G B
  omega
end

/-- Finite endpoint arithmetic, with no graph structural hypothesis hidden in it. -/
def peelRowOK (h : Nat) : Bool :=
  (List.range 18).all fun n => (List.range 18).all fun r =>
    decide (h ≤ n → h-(h-1)/2 ≤ r → r ≤ h-2 →
      r*(r-1)/2 + (h-r)*(n-r) ≤ blockUpper h (n-1))

theorem peelRow5_ok : peelRowOK 5 = true := by decide +kernel
theorem peelRow6_ok : peelRowOK 6 = true := by decide +kernel
theorem peelRow7_ok : peelRowOK 7 = true := by decide +kernel
theorem peelRow8_ok : peelRowOK 8 = true := by decide +kernel
theorem peelRow9_ok : peelRowOK 9 = true := by decide +kernel
theorem peelRow10_ok : peelRowOK 10 = true := by decide +kernel
theorem peelRow11_ok : peelRowOK 11 = true := by decide +kernel
theorem peelRow12_ok : peelRowOK 12 = true := by decide +kernel
theorem peelRow13_ok : peelRowOK 13 = true := by decide +kernel
theorem peelRow14_ok : peelRowOK 14 = true := by decide +kernel
theorem peelRow15_ok : peelRowOK 15 = true := by decide +kernel
theorem peelRow16_ok : peelRowOK 16 = true := by decide +kernel
theorem peelRow17_ok : peelRowOK 17 = true := by decide +kernel

theorem peel_rows_checked (h : Nat) (hl : 5 ≤ h) (hu : h ≤ 17) :
    peelRowOK h = true := by
  have hc : h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 ∨ h = 12 ∨ h = 13 ∨ h = 14 ∨ h = 15 ∨ h = 16 ∨ h = 17 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact peelRow5_ok
  · exact peelRow6_ok
  · exact peelRow7_ok
  · exact peelRow8_ok
  · exact peelRow9_ok
  · exact peelRow10_ok
  · exact peelRow11_ok
  · exact peelRow12_ok
  · exact peelRow13_ok
  · exact peelRow14_ok
  · exact peelRow15_ok
  · exact peelRow16_ok
  · exact peelRow17_ok

theorem peel_numeric_bound (h n r : Nat) (hh : 5 ≤ h) (hn : h ≤ n)
    (hmax : n ≤ 17) (hrl : h-(h-1)/2 ≤ r) (hru : r ≤ h-2) :
    r*(r-1)/2 + (h-r)*(n-r) ≤ blockUpper h (n-1) := by
  have hc := peel_rows_checked h hh (by omega)
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hc n
    (List.mem_range.mpr (by omega))) r (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true hrow) hn hrl hru

/-- Conditional Kopylov edge bound. The structural alternative giving Peels
is a separate, explicitly stated obligation. -/
theorem block_bound_of_peeling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (h : Nat) (hh : 5 ≤ h)
    (hn : h ≤ A.card) (hmax : A.card ≤ 17)
    (hrl : h-(h-1)/2 ≤ B.card) (hru : B.card ≤ h-2)
    (hp : Peels G (h-B.card) A B) :
    edgeCount (G.induce (↑A : Set V)) ≤ blockUpper h (A.card-1) :=
  (peels_clique_budget G _ hp).trans
    (peel_numeric_bound h A.card B.card hh hn hmax hrl hru)

#print axioms peelRow5_ok
#print axioms peelRow6_ok
#print axioms peelRow7_ok
#print axioms peelRow8_ok
#print axioms peelRow9_ok
#print axioms peelRow10_ok
#print axioms peelRow11_ok
#print axioms peelRow12_ok
#print axioms peelRow13_ok
#print axioms peelRow14_ok
#print axioms peelRow15_ok
#print axioms peelRow16_ok
#print axioms peelRow17_ok
#print axioms induced_insert_edges
#print axioms peels_edge_budget
#print axioms peels_prefix
#print axioms induced_clique_cap
#print axioms peels_clique_budget
#print axioms peel_rows_checked
#print axioms peel_numeric_bound
#print axioms block_bound_of_peeling

end Erdos580.Target35Kernel
