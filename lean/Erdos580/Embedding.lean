import Erdos580.Basic
namespace Erdos580
theorem extend_injection {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (f : W → V)
    (hf : Function.Injective f) (p : W)
    (hdeg : Fintype.card W < (neighbors G (f p)).card) :
    ∃ g : Option W → V, Function.Injective g ∧
      (∀ w, g (some w) = f w) ∧ G.Adj (f p) (g none) := by
  classical
  let U : Finset V := Finset.univ.image f
  have hu : U.card ≤ Fintype.card W := by
    simpa [U] using (Finset.card_image_le (s := (Finset.univ : Finset W)) (f := f))
  obtain ⟨x, hx, hfree⟩ := free_neighbor (neighbors G (f p)) U (lt_of_le_of_lt hu hdeg)
  have hxadj : G.Adj (f p) x := by simpa [neighbors] using hx
  have hnf : ∀ w : W, x ≠ f w := by
    intro w hw
    apply hfree
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw.symm⟩
  let g : Option W → V := fun w => w.elim x f
  refine ⟨g, ?_, fun _ => rfl, hxadj⟩
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact False.elim (hnf b hab)
  | some a =>
    cases b with
    | none => exact False.elim (hnf a hab.symm)
    | some b => exact congrArg some (hf hab)
theorem required_edges_forbidden {V W : Type*}
    (G : SimpleGraph V) (T : SimpleGraph W) (f : W → V)
    (hf : Function.Injective f) (id : V → V → Nat)
    (D X : Finset Nat)
    (hselected : ∀ u v, id u v ∈ X → G.Adj u v)
    (hrequired : ∀ u v, T.Adj u v →
      G.Adj (f u) (f v) ∨ id (f u) (f v) ∈ D)
    (habsent : ¬ Contains G T) : ¬ D ⊆ X := by
  intro hsub
  apply habsent
  refine ⟨f, hf, ?_⟩
  intro u v huv
  rcases hrequired u v huv with he | he
  · exact he
  · exact hselected _ _ (hsub he)
end Erdos580
