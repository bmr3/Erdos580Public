import Erdos580.EdgeCounts

namespace Erdos580
open scoped BigOperators
section
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutEdges (G : SimpleGraph V) (X Y : Finset V) : Nat :=
  ∑ x ∈ X, cutDegree G Y x

theorem cutEdges_symm (G : SimpleGraph V) (X Y : Finset V) :
    cutEdges G X Y = cutEdges G Y X := cutSum_symm G X Y

theorem cutDegree_le_card (G : SimpleGraph V) (Y : Finset V) (x : V) :
    cutDegree G Y x ≤ Y.card := by
  unfold cutDegree
  exact Finset.card_le_card Finset.inter_subset_right

theorem cutEdges_le_product (G : SimpleGraph V) (X Y : Finset V) :
    cutEdges G X Y ≤ X.card * Y.card := by
  classical
  unfold cutEdges
  calc
    (∑ x ∈ X, cutDegree G Y x) ≤ ∑ x ∈ X, Y.card :=
      Finset.sum_le_sum (fun x _ => cutDegree_le_card G Y x)
    _ = X.card * Y.card := by simp

theorem cutEdges_erase_left (G : SimpleGraph V) (X Y : Finset V)
    (x : V) (hx : x ∈ X) :
    cutEdges G (X.erase x) Y + cutDegree G Y x = cutEdges G X Y := by
  classical
  exact Finset.sum_erase_add X (cutDegree G Y) hx

theorem cutEdges_erase_right (G : SimpleGraph V) (X Y : Finset V)
    (y : V) (hy : y ∈ Y) :
    cutEdges G X (Y.erase y) + cutDegree G X y = cutEdges G X Y := by
  rw [cutEdges_symm G X (Y.erase y), cutEdges_symm G X Y]
  exact cutEdges_erase_left G Y X y hy

/-- A nonempty rectangle with oriented minimum degrees b+1 and a+1. -/
def HasBicore (G : SimpleGraph V) (X Y : Finset V) (a b : Nat) : Prop :=
  ∃ A B : Finset V, A ⊆ X ∧ B ⊆ Y ∧
    a+1 ≤ A.card ∧ b+1 ≤ B.card ∧
    (∀ x ∈ A, b+1 ≤ cutDegree G B x) ∧
    (∀ y ∈ B, a+1 ≤ cutDegree G A y)

/-- Rectangular peeling, with a,b equal to the degree thresholds minus one.
    The subtraction-free form avoids any truncated natural subtraction. -/
theorem rectangular_peeling (G : SimpleGraph V) (X Y : Finset V)
    (a b : Nat) (hX : a ≤ X.card) (hY : b ≤ Y.card)
    (hno : ¬ HasBicore G X Y a b) :
    cutEdges G X Y + a*b ≤ b*X.card + a*Y.card := by
  classical
  have go : ∀ n : Nat, ∀ A B : Finset V, A.card+B.card = n →
      a ≤ A.card → b ≤ B.card → ¬ HasBicore G A B a b →
      cutEdges G A B + a*b ≤ b*A.card+a*B.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A B hn hA hB hN
      by_cases ha : A.card = a
      · have h := cutEdges_le_product G A B
        rw [ha] at h ⊢
        nlinarith only [h]
      by_cases hb : B.card = b
      · have h := cutEdges_le_product G A B
        rw [hb] at h ⊢
        nlinarith only [h]
      have hAl : a+1 ≤ A.card := by omega
      have hBl : b+1 ≤ B.card := by omega
      by_cases hl : ∀ x ∈ A, b+1 ≤ cutDegree G B x
      · have hr : ¬ ∀ y ∈ B, a+1 ≤ cutDegree G A y := by
          intro hr
          exact hN ⟨A,B,Finset.Subset.refl A,Finset.Subset.refl B,hAl,hBl,hl,hr⟩
        push_neg at hr
        obtain ⟨y,hy,hydeg⟩ := hr
        have hc : (B.erase y).card+1 = B.card := by
          rw [Finset.card_erase_of_mem hy]
          omega
        have hN' : ¬ HasBicore G A (B.erase y) a b := by
          rintro ⟨C,D,hC,hD,hc',hd',hl',hr'⟩
          exact hN ⟨C,D,hC,hD.trans (Finset.erase_subset _ _),hc',hd',hl',hr'⟩
        have hlt : A.card+(B.erase y).card < n := by omega
        have hB' : b ≤ (B.erase y).card := by omega
        have hi := ih _ hlt A (B.erase y) rfl hA hB' hN'
        have he := cutEdges_erase_right G A B y hy
        nlinarith only [hi,he,hydeg,hc,show a*((B.erase y).card+1)=a*B.card by rw [hc]]
      · push_neg at hl
        obtain ⟨x,hx,hxdeg⟩ := hl
        have hc : (A.erase x).card+1 = A.card := by
          rw [Finset.card_erase_of_mem hx]
          omega
        have hN' : ¬ HasBicore G (A.erase x) B a b := by
          rintro ⟨C,D,hC,hD,hc',hd',hl',hr'⟩
          exact hN ⟨C,D,hC.trans (Finset.erase_subset _ _),hD,hc',hd',hl',hr'⟩
        have hlt : (A.erase x).card+B.card < n := by omega
        have hA' : a ≤ (A.erase x).card := by omega
        have hi := ih _ hlt (A.erase x) B rfl hA' hB hN'
        have he := cutEdges_erase_left G A B x hx
        nlinarith only [hi,he,hxdeg,hc,show b*((A.erase x).card+1)=b*A.card by rw [hc]]
  exact go _ X Y rfl hX hY hno

theorem bicore_of_dense (G : SimpleGraph V) (X Y : Finset V)
    (a b : Nat) (hX : a ≤ X.card) (hY : b ≤ Y.card)
    (h : b*X.card+a*Y.card < cutEdges G X Y+a*b) :
    HasBicore G X Y a b := by
  by_contra hn
  exact (not_le_of_gt h) (rectangular_peeling G X Y a b hX hY hn)

/-- The balanced version P_k, in the shifted parameters a,b. -/
theorem balanced_peeling (G : SimpleGraph V) (X Y : Finset V)
    (a b k : Nat) (hX : X.card=k) (hY : Y.card=k)
    (ha : a ≤ k) (hb : b ≤ k) (hn : ¬ HasBicore G X Y a b) :
    cutEdges G X Y+a*b ≤ k*(a+b) := by
  have h := rectangular_peeling G X Y a b (by omega) (by omega) hn
  rw [hX,hY] at h
  nlinarith only [h]
/-- Split the low side by its original degree. The high-degree rectangle
must contain a bicore or satisfy the rectangular bound; the complement
contributes at most D edges per vertex. -/
theorem degree_filtered_peeling (G : SimpleGraph V) (X Y : Finset V)
    (a b D : Nat) (hX : a ≤ X.card) :
    let Z := Y.filter (fun y => D < cutDegree G X y)
    ¬ HasBicore G X Z a b →
    cutEdges G X Y ≤
      (if b ≤ Z.card then b*X.card+a*Z.card-a*b
       else X.card*Z.card) + D*(Y.card-Z.card) := by
  classical
  dsimp only
  let Z := Y.filter (fun y => D < cutDegree G X y)
  change ¬ HasBicore G X Z a b → cutEdges G X Y ≤
    (if b ≤ Z.card then b*X.card+a*Z.card-a*b
     else X.card*Z.card) + D*(Y.card-Z.card)
  intro hn
  have hsub : Z ⊆ Y := Finset.filter_subset _ _
  have hcard := Finset.card_le_card hsub
  have hsplit : cutEdges G X Y =
      cutEdges G X Z + cutEdges G X (Y \ Z) := by
    rw [cutEdges_symm G X Y, cutEdges_symm G X Z,
      cutEdges_symm G X (Y \ Z)]
    unfold cutEdges
    exact (Finset.sum_sdiff hsub).symm.trans (Nat.add_comm _ _)
  have hlow : cutEdges G X (Y \ Z) ≤ D*(Y.card-Z.card) := by
    rw [cutEdges_symm]
    unfold cutEdges
    calc
      (∑ y ∈ Y \ Z, cutDegree G X y) ≤ ∑ y ∈ Y \ Z, D := by
        apply Finset.sum_le_sum
        intro y hy
        have hy' := Finset.mem_sdiff.mp hy
        by_contra hh
        exact hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, by omega⟩)
      _ = D*(Y.card-Z.card) := by
        simp [Finset.card_sdiff_of_subset hsub, Nat.mul_comm]
  by_cases hb : b ≤ Z.card
  · simp only [if_pos hb]
    have hp := rectangular_peeling G X Z a b hX hb hn
    omega
  · simp only [if_neg hb]
    have hp := cutEdges_le_product G X Z
    omega

end
#print axioms degree_filtered_peeling
#print axioms rectangular_peeling
#print axioms bicore_of_dense
#print axioms balanced_peeling
end Erdos580
