import Mathlib
namespace Erdos580.Revision2
theorem equality_leaf_count (k f r : Nat) (hkr : k = f + r)
    (hf : 1 ≤ f) (hcliques : 2 * (f - 1) ≤ k) : f ≤ r + 2 := by
  omega

theorem cyclic_span (c p q : Nat) (hc : 12 ≤ c)
    (hp : p ≤ 3) (hq : q ≤ 3)
    (h : ¬ (4 ≤ p + q ∧ p + q ≤ c - 4)) : p + q ≤ 3 := by
  omega

def positions (c mask : Nat) : List Nat :=
  (List.range c).filter (fun i => mask.testBit i)

def independent (c mask : Nat) : Bool :=
  let xs := positions c mask
  xs.all (fun i => xs.all (fun j =>
    !(decide (i + 4 ≤ j ∧ j + 4 ≤ i + c))))

def alphaBound (c : Nat) : Bool :=
  (List.range (2 ^ c)).all (fun mask =>
    !independent c mask || decide ((positions c mask).length ≤ 4))

def alphaFour (c : Nat) : Bool :=
  alphaBound c && independent c 15 && decide ((positions c 15).length = 4)

set_option maxHeartbeats 0 in
theorem alpha12 : alphaFour 12 = true := by native_decide
set_option maxHeartbeats 0 in
theorem alpha13 : alphaFour 13 = true := by native_decide
set_option maxHeartbeats 0 in
theorem alpha14 : alphaFour 14 = true := by native_decide
#print axioms equality_leaf_count
#print axioms cyclic_span
#print axioms alpha12
#print axioms alpha13
#print axioms alpha14
end Erdos580.Revision2
