import Mathlib
namespace Erdos580
namespace Refutation
open Finset
abbrev Clause := Finset Nat
abbrev Clauses := List Clause

def Avoid (C : Clauses) (X : Finset Nat) : Prop :=
  ∀ f ∈ C, ¬ f ⊆ X

inductive Cert where
  | conflict (f : Clause)
  | bound (groups : List (Finset Nat))
  | drop (v : Nat) (f : Clause) (next : Cert)
  | split (v : Nat) (yes no : Cert)

def Valid (C : Clauses) (target : Nat) (S P : Finset Nat) : Cert → Prop
  | .conflict f => f ∈ C ∧ f ⊆ S
  | .bound gs => S.card + gs.length < target ∧
      (∀ x ∈ P, ∃ g ∈ gs, x ∈ g) ∧
      (∀ g ∈ gs, ∀ x ∈ g, ∀ y ∈ g, x ≠ y → ({x,y} : Finset Nat) ∈ C)
  | .drop v f next => v ∈ P ∧ f ∈ C ∧ f ⊆ insert v S ∧
      Valid C target S (P.erase v) next
  | .split v yes no => v ∈ P ∧
      Valid C target (insert v S) (P.erase v) yes ∧
      Valid C target S (P.erase v) no

private theorem cover_card (gs : List (Finset Nat)) (X : Finset Nat)
    (hc : ∀ x ∈ X, ∃ g ∈ gs, x ∈ g)
    (hs : ∀ g ∈ gs, (X ∩ g).card ≤ 1) : X.card ≤ gs.length := by
  induction gs generalizing X with
  | nil =>
    have he : X = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨g, hg, _⟩ := hc x hx
        simp at hg
      · intro hx
        simp at hx
    simp [he]
  | cons g gs ih =>
    have ht : ∀ x ∈ X \ g, ∃ q ∈ gs, x ∈ q := by
      intro x hx
      obtain ⟨q, hq, hxq⟩ := hc x (Finset.mem_sdiff.mp hx).1
      rcases List.mem_cons.mp hq with h | h
      · subst q
        exact False.elim ((Finset.mem_sdiff.mp hx).2 hxq)
      · exact ⟨q,h,hxq⟩
    have hst : ∀ q ∈ gs, ((X \ g) ∩ q).card ≤ 1 := by
      intro q hq
      apply le_trans (Finset.card_le_card ?_) (hs q (List.mem_cons_of_mem _ hq))
      intro x hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1,
        (Finset.mem_inter.mp hx).2⟩
    have h₁ := ih (X \ g) ht hst
    have h₂ := hs g (by simp)
    have h₃ := Finset.card_sdiff_add_card_inter X g
    simp only [List.length_cons]
    omega

theorem sound (C : Clauses) (target : Nat) (cert : Cert)
    (S P X : Finset Nat) (hv : Valid C target S P cert)
    (hS : S ⊆ X) (hP : X ⊆ S ∪ P)
    (ht : target ≤ X.card) (ha : Avoid C X) : False := by
  induction cert generalizing S P with
  | conflict f =>
    obtain ⟨hf,hsub⟩ := hv
    exact ha f hf (fun x hx => hS (hsub hx))
  | bound gs =>
    obtain ⟨hb,hcov,hpair⟩ := hv
    have hcover : ∀ x ∈ X \ S, ∃ g ∈ gs, x ∈ g := by
      intro x hx
      rcases Finset.mem_union.mp (hP (Finset.mem_sdiff.mp hx).1) with hm | hm
      · exact False.elim ((Finset.mem_sdiff.mp hx).2 hm)
      · exact hcov x hm
    have hone : ∀ g ∈ gs, ((X \ S) ∩ g).card ≤ 1 := by
      intro g hg
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra hne
      have hf := hpair g hg x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hne
      apply ha _ hf
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).1
    have h₁ := cover_card gs (X \ S) hcover hone
    have h₂ := Finset.card_sdiff_add_card_eq_card hS
    omega
  | drop v f next ih =>
    obtain ⟨_,hf,hsub,hn⟩ := hv
    have hnot : v ∉ X := by
      intro hx
      apply ha f hf
      intro z hz
      rcases Finset.mem_insert.mp (hsub hz) with rfl | hz
      · exact hx
      · exact hS hz
    apply ih S (P.erase v) hn hS
    intro z hz
    rcases Finset.mem_union.mp (hP hz) with hzS | hzP
    · exact Finset.mem_union_left _ hzS
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by
        intro he; subst z; exact hnot hz, hzP⟩)
  | split v yes no ihY ihN =>
    obtain ⟨_,hy,hn⟩ := hv
    by_cases h : v ∈ X
    · have hnew : insert v S ⊆ X := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h
        · exact hS hz
      apply ihY (insert v S) (P.erase v) hy hnew
      intro z hz
      by_cases he : z = v
      · subst z; simp
      · rcases Finset.mem_union.mp (hP hz) with hzS | hzP
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzS)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he,hzP⟩)
    · apply ihN S (P.erase v) hn hS
      intro z hz
      rcases Finset.mem_union.mp (hP hz) with hzS | hzP
      · exact Finset.mem_union_left _ hzS
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by
          intro he; subst z; exact h hz, hzP⟩)
end Refutation
end Erdos580
