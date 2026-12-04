import Erdos580.EqualityLayouts
import Erdos580.TreeCover

namespace Erdos580.Equality
open GraphConnection

abbrev Edges := List (Nat × Nat)

/-- Relabeling witness for the seeded greedy argument. -/
def orderImage {n : Nat} (hn : 0<n) (row : Array Nat) (u : Fin n) : Fin n :=
  ⟨(row[u.val]?.getD 0)%n,Nat.mod_lt _ hn⟩

def SeedOK {n : Nat} (hn : 0<n) (es ordered : Edges) (row : Array Nat) : Prop :=
  let f := orderImage hn row
  (∀ u v : Fin n, f u=f v → u=v) ∧
  (∀ u v : Fin n, (pattern n ordered).Adj u v ↔ (pattern n es).Adj (f u) (f v)) ∧
  (∀ u v : Fin n, u.val<3 → v.val<3 → (pattern n ordered).Adj u v →
      u.val+1=v.val ∨ v.val+1=u.val) ∧
  (∀ x : Fin n, 3≤x.val → ∃ p : Fin n, p.val<x.val ∧ (pattern n ordered).Adj x p ∧
      ∀ y : Fin n, y.val<x.val → (pattern n ordered).Adj x y → y=p) ∧
  (∀ x p : Fin n, x.val+1=n → (pattern n ordered).Adj x p → p.val=0)

instance seedOKDecidable {n : Nat} (hn : 0<n) (es ordered : Edges) (row : Array Nat) :
    Decidable (SeedOK hn es ordered row) := by
  unfold SeedOK
  infer_instance

theorem no_inducedP3_of_seedOK {V : Type} [Fintype V] [DecidableEq V]
    {n : Nat} (hn : 0<n) (h4 : 4≤n) (es ordered : Edges) (row : Array Nat)
    (h : SeedOK hn es ordered row) (G : SimpleGraph V)
    (hdegree : ∀ v, n-2≤(neighbors G v).card)
    (hfree : ¬ Contains G (pattern n es)) :
    ∀ x y z, G.Adj x y → G.Adj y z → x≠z → G.Adj x z := by
  classical
  let f := orderImage hn row
  have hf : Function.Injective f := fun u v he => h.1 u v he
  let e : pattern n ordered ≃g pattern n es :=
    { toEquiv := Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
      map_rel_iff' := fun {u v} => (h.2.1 u v).symm }
  have hfree' : ¬ Contains G (pattern n ordered) := by
    intro hc
    exact hfree (contains_of_target_iso G _ _ e.symm hc)
  exact no_inducedP3_of_regular_ordered_free h4 G (pattern n ordered) hdegree
    h.2.2.1 h.2.2.2.1 h.2.2.2.2 hfree'

inductive EqualityLayout (n : Nat) where
  | star (p : Fin n)
  | branch (a s : Nat) (r : Fin a) (core : Edges) (row : Array Nat)
      (ordered : Edges) (seed : Array Nat)

def LayoutOK {n : Nat} (hn : 0<n) (es : Edges) : EqualityLayout n → Prop
  | .star p => ∀ u v : Fin n, (pattern n es).Adj u v → u=p ∨ v=p
  | .branch a s r core row ordered seed =>
    2≤a ∧ 0<s ∧ 4≤n ∧ TerminalOK (s:=s) hn es core r row ∧
      SeedOK hn es ordered seed

instance layoutOKDecidable {n : Nat} (hn : 0<n) (es : Edges) (r : EqualityLayout n) :
    Decidable (LayoutOK hn es r) := by
  cases r <;> unfold LayoutOK <;> infer_instance

/-- All checked layouts yield regularity, and all branch layouts
additionally yield the uniform complete-component divisibility. -/
theorem regular_of_layoutOK {n : Nat} (h2 : 2≤n) (es : Edges)
    (r : EqualityLayout n) (h : LayoutOK (by omega) es r)
    (hT : (pattern n es).IsTree) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0<Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(n-2)*Fintype.card V)
    (hfree : ¬ Contains G (pattern n es)) :
    ∀ v, (neighbors G v).card=n-2 := by
  cases r with
  | star p =>
    cases n with
    | zero => omega
    | succ m =>
      have he : m+1-2=m-1 := by omega
      rw [he] at heq ⊢
      exact regular_of_star_layout (by omega) (pattern (m+1) es) p h G heq hfree
  | branch a s r core row ordered seed =>
    obtain ⟨ha,hs,h4,ht,_⟩ := h
    obtain ⟨⟨e⟩,hc⟩ := terminalOK_sound (by omega : 0<n) es core r row ht
    exact regular_of_terminal_layout (pattern n es) hT (pattern a core) r ha hs hc e G hn heq hfree

theorem dvd_of_branch_layoutOK {n a s : Nat} (h2 : 2≤n) (es core ordered : Edges)
    (r : Fin a) (row seed : Array Nat)
    (h : LayoutOK (by omega : 0<n) es (.branch a s r core row ordered seed))
    (hT : (pattern n es).IsTree) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0<Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(n-2)*Fintype.card V)
    (hfree : ¬ Contains G (pattern n es)) :
    n-1 ∣ Fintype.card V := by
  have hreg := regular_of_layoutOK h2 es (.branch a s r core row ordered seed) h hT G hn heq hfree
  obtain ⟨_,_,h4,_,hseed⟩ := h
  have hl := no_inducedP3_of_seedOK (by omega) h4 es ordered seed hseed G
    (fun v => le_of_eq (hreg v).symm) hfree
  have hd := order_dvd_of_no_inducedP3 G (n-2) hreg hl
  have he : n-2+1=n-1 := by omega
  rw [he] at hd
  exact hd

def LayoutTableOK {n : Nat} (hn : 0<n) (xs : Array Edges)
    (rs : Array (EqualityLayout n)) : Prop :=
  rs.size=xs.size ∧ ∀ i : Fin xs.size,
    if h : i.val<rs.size then LayoutOK hn xs[i.val] rs[i.val] else False

instance layoutTableOKDecidable {n : Nat} (hn : 0<n) (xs : Array Edges)
    (rs : Array (EqualityLayout n)) : Decidable (LayoutTableOK hn xs rs) := by
  unfold LayoutTableOK
  letI (i : Fin xs.size) : Decidable (if h : i.val<rs.size then LayoutOK hn xs[i.val] rs[i.val] else False) := by
    split <;> infer_instance
  infer_instance

#print axioms no_inducedP3_of_seedOK
#print axioms regular_of_layoutOK
#print axioms dvd_of_branch_layoutOK

/-- Coverage stated on exactly the same edge arrays as the layout table.
No ordering agreement between independent Python generators is assumed. -/
def CoversRows (n : Nat) (xs : Array Edges) : Prop :=
  ∀ T : SimpleGraph (Fin n), T.IsTree →
    ∃ i : Fin xs.size, Nonempty (T ≃g pattern n xs[i.val])

theorem coversRows_of_treeCover (reps : (n : Nat) → List (SimpleGraph (Fin n)))
    (n : Nat) (xs : Array Edges)
    (hcover : TreeCover reps n)
    (hrows : reps n = List.ofFn (fun i : Fin xs.size => pattern n xs[i.val])) :
    CoversRows n xs := by
  intro T hT
  obtain ⟨Q,hQ,he⟩ := hcover T hT
  rw [hrows] at hQ
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hQ
  exact ⟨i,by simpa only [hi] using he⟩

/-- The table's verified lookup provides a usable layout witness for
each representative, not just an aggregate count. -/
theorem layoutTable_lookup {n : Nat} (hn : 0<n) (xs : Array Edges)
    (rs : Array (EqualityLayout n)) (h : LayoutTableOK hn xs rs)
    (i : Fin xs.size) :
    ∃ r : EqualityLayout n, LayoutOK hn xs[i.val] r := by
  have hi : i.val < rs.size := by rw [h.1]; exact i.isLt
  have hh := h.2 i
  rw [dif_pos hi] at hh
  exact ⟨rs[i.val],hh⟩

/-- Once coverage and the finite layout table are proved for a size,
regularity holds for every tree of that size, with no layout assumption
on the actual tree in the statement. -/
theorem regular_of_covered_layout_table {n : Nat} (h2 : 2≤n)
    (xs : Array Edges) (rs : Array (EqualityLayout n))
    (hcover : CoversRows n xs) (hrows : LayoutTableOK (by omega) xs rs)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 0<Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(n-2)*Fintype.card V)
    (hfree : ¬ Contains G T) :
    ∀ v, (neighbors G v).card=n-2 := by
  obtain ⟨i,⟨e⟩⟩ := hcover T hT
  obtain ⟨r,hr⟩ := layoutTable_lookup (by omega : 0<n) xs rs hrows i
  have hQ : (pattern n xs[i.val]).IsTree := e.isTree_iff.mp hT
  have hfreeQ : ¬ Contains G (pattern n xs[i.val]) :=
    fun hc => hfree (contains_of_target_iso G T _ e hc)
  exact regular_of_layoutOK h2 xs[i.val] r hr hQ G hn heq hfreeQ

/-- In the nonstar case the same finite table proves the divisibility
required for excluding core-density equality. -/
theorem dvd_of_covered_nonstar_layout_table {n : Nat} (h2 : 2≤n)
    (xs : Array Edges) (rs : Array (EqualityLayout n))
    (hcover : CoversRows n xs) (hrows : LayoutTableOK (by omega) xs rs)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (hstar : ¬ ∃ p : Fin n, ∀ u v, T.Adj u v → u=p ∨ v=p)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 0<Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(n-2)*Fintype.card V)
    (hfree : ¬ Contains G T) :
    n-1 ∣ Fintype.card V := by
  obtain ⟨i,⟨e⟩⟩ := hcover T hT
  obtain ⟨r,hr⟩ := layoutTable_lookup (by omega : 0<n) xs rs hrows i
  have hQ : (pattern n xs[i.val]).IsTree := e.isTree_iff.mp hT
  have hfreeQ : ¬ Contains G (pattern n xs[i.val]) :=
    fun hc => hfree (contains_of_target_iso G T _ e hc)
  cases r with
  | star p =>
    exfalso
    apply hstar
    refine ⟨e.symm p,?_⟩
    intro u v huv
    have h := hr (e u) (e v) (e.toHom.map_adj huv)
    rcases h with h | h
    · exact Or.inl (e.injective (h.trans (e.apply_symm_apply p).symm))
    · exact Or.inr (e.injective (h.trans (e.apply_symm_apply p).symm))
  | branch a s p core row ordered seed =>
    exact dvd_of_branch_layoutOK h2 xs[i.val] core ordered p row seed hr hQ G hn heq hfreeQ

#print axioms coversRows_of_treeCover
#print axioms layoutTable_lookup
#print axioms regular_of_covered_layout_table
#print axioms dvd_of_covered_nonstar_layout_table

end Erdos580.Equality
