import Erdos580.LeafExtension

namespace Erdos580

/-- A simple path, with its length measured in vertices. -/
def PathSequence {V : Type*} (G : SimpleGraph V) {n : Nat}
    (z : Fin n → V) : Prop :=
  Function.Injective z ∧
  ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (z i) (z j)

/-- An unused neighbor of the last vertex extends an injective path
by one vertex. This is independent of the shape of the target tree. -/
theorem pathSequence_extend {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : Nat} (hn : 0 < n)
    (z : Fin n → V) (hz : PathSequence G z) (w : V)
    (hfresh : ∀ i, z i ≠ w)
    (hadj : G.Adj (z ⟨n-1,by omega⟩) w) :
    ∃ z' : Fin (n+1) → V, PathSequence G z' := by
  classical
  let z' : Fin (n+1) → V := fun i =>
    if hi : i.val < n then z ⟨i.val,hi⟩ else w
  refine ⟨z',?_,?_⟩
  · intro i j hij
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · have h : z ⟨i.val,hi⟩ = z ⟨j.val,hj⟩ := by
        simpa [z',hi,hj] using hij
      exact Fin.ext (congrArg (fun x : Fin n => x.val) (hz.1 h))
    · exact False.elim (hfresh ⟨i.val,hi⟩ (by simpa [z',hi,hj] using hij))
    · exact False.elim (hfresh ⟨j.val,hj⟩ (by simpa [z',hi,hj] using hij.symm))
    · apply Fin.ext
      have hi' := i.isLt
      have hj' := j.isLt
      omega
  · intro i j hij
    have hj' := j.isLt
    have hi : i.val < n := by omega
    by_cases hj : j.val < n
    · simpa [z',hi,hj] using hz.2 ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    · have he : (⟨i.val,hi⟩ : Fin n) = ⟨n-1,by omega⟩ := by
        apply Fin.ext
        change i.val = n-1
        omega
      simpa [z',hi,hj,he] using hadj

/-- In particular, a path with at most k vertices ending at a vertex
of degree at least k cannot be maximal: the endpoint itself does not
consume any of its neighbors. -/
theorem pathSequence_extend_of_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : Nat} (hn : 0 < n)
    (z : Fin n → V) (hz : PathSequence G z)
    (hd : n ≤ (neighbors G (z ⟨n-1,by omega⟩)).card) :
    ∃ z' : Fin (n+1) → V, PathSequence G z' := by
  classical
  let last : Fin n := ⟨n-1,by omega⟩
  let U := ((Finset.univ : Finset (Fin n)).erase last).image z
  have hU : U.card < n := by
    have hh : U.card ≤ ((Finset.univ : Finset (Fin n)).erase last).card :=
      Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ last),Finset.card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨w,hw,hnot⟩ := free_neighbor (neighbors G (z last)) U
    (hU.trans_le hd)
  have ha := (mem_neighbors_iff G (z last) w).mp hw
  have hfresh : ∀ i, z i ≠ w := by
    intro i he
    by_cases hi : i = last
    · subst i
      exact ha.ne he
    · exact hnot (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,he⟩)
  exact pathSequence_extend G hn z hz w hfresh ha

/-- A path body with all other vertices attached to a single designated
center. No unproved classification of the target is assumed. -/
def PathStarLayout {W : Type*} [DecidableEq W] (T : SimpleGraph W)
    (A : Finset W) (p : W) (d : Nat) (idx : W → Nat) : Prop :=
  p ∈ A ∧
  (∀ x ∈ A, idx x < d) ∧
  Set.InjOn idx (A : Set W) ∧
  (∀ u ∈ A, ∀ v ∈ A, T.Adj u v →
    idx u+1=idx v ∨ idx v+1=idx u) ∧
  (∀ x, x ∉ A → ∀ y, T.Adj x y → y=p)

/-- The shifting argument of Bazgan--Li--Wozniak, Corollary 9.
One extra vertex on the host path permits choosing a high-degree
image of the center; the verified leaf-restoration theorem does
the rest. It is enough that the low side is independent. -/
theorem contains_pathStar_of_path {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (X : Finset V)
    (hind : ∀ x y, x ∉ X → y ∉ X → ¬ G.Adj x y)
    (hdeg : ∀ x ∈ X, Fintype.card W ≤ (neighbors G x).card)
    (A : Finset W) (p : W) (d : Nat) (idx : W → Nat)
    (hlayout : PathStarLayout T A p d idx)
    (z : Fin (d+1) → V) (hz : PathSequence G z) :
    Contains G T := by
  classical
  obtain ⟨hp,hidx,hi,hE,hrest⟩ := hlayout
  have hpd := hidx p hp
  let l : Fin (d+1) := ⟨idx p,by omega⟩
  let r : Fin (d+1) := ⟨idx p+1,by omega⟩
  have hpair : G.Adj (z l) (z r) := hz.2 l r rfl
  have hr : z l ∉ X → z r ∈ X := by
    intro hl
    by_contra hn
    exact hind _ _ hl hn hpair
  let s : Nat := if z l ∈ X then 0 else 1
  have hs : s ≤ 1 := by
    dsimp [s]
    split <;> omega
  let index : W → Fin (d+1) := fun u =>
    ⟨(idx u+s)%(d+1), Nat.mod_lt _ (by omega)⟩
  have hval : ∀ u ∈ A, (index u).val = idx u+s := by
    intro u hu
    change (idx u+s)%(d+1) = idx u+s
    exact Nat.mod_eq_of_lt (by have h := hidx u hu; omega)
  have hcenter : z (index p) ∈ X := by
    by_cases h : z l ∈ X
    · have he : index p = l := by
        apply Fin.ext
        rw [hval p hp]
        simp [s,h,l]
      rwa [he]
    · have he : index p = r := by
        apply Fin.ext
        rw [hval p hp]
        simp [s,h,r]
      rw [he]
      exact hr h
  apply restore_leaves G T A (z ∘ index)
  refine ⟨?_,?_,?_⟩
  · intro u hu v hv he
    change u ∈ A at hu
    change v ∈ A at hv
    apply hi hu hv
    have h := congrArg (fun i : Fin (d+1) => i.val) (hz.1 he)
    change (index u).val = (index v).val at h
    rw [hval u hu,hval v hv] at h
    omega
  · intro u hu v hv huv
    change G.Adj (z (index u)) (z (index v))
    rcases hE u hu v hv huv with h | h
    · apply hz.2
      rw [hval u hu,hval v hv]
      omega
    · apply G.symm
      apply hz.2
      rw [hval u hu,hval v hv]
      omega
  · intro x hx
    exact ⟨p,hp,hrest x hx,hdeg _ hcenter⟩

/-- Specialization to the normalized host family in Target27. -/
theorem normalized_pathStar_of_path {k : Nat}
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k))
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (A : Finset (Fin k)) (p : Fin k) (d : Nat) (idx : Fin k → Nat)
    (hlayout : PathStarLayout T A p d idx)
    (z : Fin (d+1) → Fin (2*k)) (hz : PathSequence G z) :
    Contains G T := by
  apply contains_pathStar_of_path G T (high G k) hind ?_ A p d idx hlayout z hz
  intro v hv
  simpa only [Fintype.card_fin] using (mem_high_iff G k v).mp hv

#print axioms pathSequence_extend
#print axioms pathSequence_extend_of_degree
#print axioms contains_pathStar_of_path
#print axioms normalized_pathStar_of_path
end Erdos580
