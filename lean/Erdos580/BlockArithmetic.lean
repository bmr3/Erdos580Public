import Erdos580.Basic

namespace Erdos580

/-- Kopylov's numerical upper bound for a block of weight w = |B|-1.
The graph-theoretic theorem supplying this bound is a separate obligation. -/
def blockUpper (h w : Nat) : Nat :=
  let n := w+1
  if n < h then n*(n-1)/2
  else
    let f := fun a : Nat => (h-a)*(h-a-1)/2+a*(n-h+a)
    max (f 2) (f ((h-1)/2))

def blockTotal (h : Nat) (ws : List Nat) : Nat :=
  (ws.map (blockUpper h)).sum

/-- Enumerate all ordered lists of positive weights of total at most budget.
Fuel is the maximum length, so this definition is structurally recursive. -/
def weightLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | fuel+1, budget =>
    [] :: (List.range budget).flatMap (fun i =>
      (weightLists fuel (budget-(i+1))).map (fun ws => (i+1)::ws))

/-- No integer partition can be omitted: even all ordered compositions
with bounded total and positive entries occur in the enumerator. -/
theorem mem_weightLists (fuel budget : Nat) (ws : List Nat)
    (hlen : ws.length ≤ fuel) (hsum : ws.sum ≤ budget)
    (hpos : ∀ w ∈ ws, 0 < w) :
    ws ∈ weightLists fuel budget := by
  induction fuel generalizing budget ws with
  | zero =>
    cases ws with
    | nil => simp [weightLists]
    | cons w ws => simp at hlen
  | succ fuel ih =>
    cases ws with
    | nil => simp [weightLists]
    | cons w ws =>
      have hw := hpos w (by simp)
      have hwb : w ≤ budget := by simp only [List.sum_cons] at hsum; omega
      have htail : ws.sum ≤ budget-w := by simp only [List.sum_cons] at hsum; omega
      have hlen' : ws.length ≤ fuel := by simp only [List.length_cons] at hlen; omega
      have hmem := ih (budget-w) ws hlen' htail
        (fun x hx => hpos x (by simp [hx]))
      have he : w-1+1=w := by omega
      simp only [weightLists,List.mem_cons]
      right
      apply List.mem_flatMap.mpr
      refine ⟨w-1,List.mem_range.mpr (by omega),?_⟩
      rw [he]
      exact List.mem_map.mpr ⟨ws,hmem,rfl⟩

theorem length_le_weight_sum (ws : List Nat)
    (hpos : ∀ w ∈ ws, 0 < w) : ws.length ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := hpos w (by simp)
    have hh := ih (fun x hx => hpos x (by simp [hx]))
    simp only [List.length_cons,List.sum_cons]
    omega

def blockPatterns (k h m : Nat) : List (List Nat) :=
  (weightLists (k-1) (k-1)).filter (fun ws => m ≤ blockTotal h ws)

/-- Transfer any actual block decomposition satisfying the weight and
edge-budget inequalities into the finite list of surviving patterns. -/
theorem block_pattern_complete (k h m : Nat) (ws : List Nat)
    (hpos : ∀ w ∈ ws, 0 < w) (hsum : ws.sum ≤ k-1)
    (hm : m ≤ blockTotal h ws) : ws ∈ blockPatterns k h m := by
  have hlen := (length_le_weight_sum ws hpos).trans hsum
  have hmem := mem_weightLists (k-1) (k-1) ws hlen hsum hpos
  simp [blockPatterns,hmem,hm]

/-- Table 3, including the two auxiliary order-28 rows. These are tiny
closed computations, independent of the 84 long-cycle certificates. -/
theorem block_table_11 : blockPatterns 11 8 32 = [] := by native_decide
theorem block_table_12 : blockPatterns 12 8 36 = [[5,6],[6,5]] := by native_decide
theorem block_table_13_short : blockPatterns 13 8 42 = [[6,6]] := by native_decide
theorem block_table_13_spider :
    blockPatterns 13 9 41 = [[5,7],[6,6],[7,5],[12]] := by native_decide
theorem block_table_14_short : blockPatterns 14 8 48 = [] := by native_decide
theorem block_table_14_dense : blockPatterns 14 10 50 = [[5,8],[8,5]] := by native_decide

/-- A direct consequence: no such weight decomposition exists at k=11. -/
theorem block_no_short_11 (ws : List Nat)
    (hpos : ∀ w ∈ ws, 0 < w) (hsum : ws.sum ≤ 10)
    (hm : 32 ≤ blockTotal 8 ws) : False := by
  have h := block_pattern_complete 11 8 32 ws hpos hsum hm
  rw [block_table_11] at h
  simp at h

#print axioms mem_weightLists
#print axioms block_pattern_complete
#print axioms block_table_11
#print axioms block_table_12
#print axioms block_table_13_short
#print axioms block_table_13_spider
#print axioms block_table_14_short
#print axioms block_table_14_dense
#print axioms block_no_short_11
end Erdos580
