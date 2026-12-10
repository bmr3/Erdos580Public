import Target35Kernel.KopylovCrossPath
import Mathlib.Order.Preorder.Finite

namespace Erdos580.Target35Kernel
open Erdos580 Screening

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding exactly the unordered edge xy. -/
def addMissingEdge (G : SimpleGraph V) (x y : V) (hne : x ≠ y) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)
  symm := by
    intro a b hab
    rcases hab with hab | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl (G.symm hab)
    · exact Or.inr (Or.inr ⟨hb,ha⟩)
    · exact Or.inr (Or.inl ⟨hb,ha⟩)
  loopless := ⟨by
    intro a ha
    rcases ha with ha | ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact G.irrefl ha
    · exact hne (hx.symm.trans hy)
    · exact hne (hx.symm.trans hy)⟩

theorem le_addMissingEdge (G : SimpleGraph V) (x y : V) (hne : x ≠ y) :
    G ≤ addMissingEdge G x y hne := by
  intro a b hab
  exact Or.inl hab

theorem pathSequence_mono_graph {G H : SimpleGraph V} (h : G ≤ H)
    {t : Nat} {z : Fin t → V} (hz : PathSequence G z) : PathSequence H z :=
  ⟨hz.1,fun i j hij => h (hz.2 i j hij)⟩

theorem circumference_mono_graph {G H : SimpleGraph V} (hle : G ≤ H)
    {r : Nat} (h : CircumferenceLE H r) : CircumferenceLE G r := by
  intro t ht hrt hex
  obtain ⟨z,hz⟩ := hex
  exact h t ht hrt ⟨z,pathSequence_mono_graph hle hz.1,hle hz.2⟩

/-- Cut a cycle at a specified cyclic edge by rotating its successor to zero. -/
theorem rotated_missing_closure (G : SimpleGraph V) {t : Nat} (ht : 0<t)
    (z : Fin t → V) (i j : Fin t)
    (hstep : i.val+1=j.val ∨ (i.val+1=t ∧ j.val=0)) :
    (z ∘ cycleShift j) ⟨0,ht⟩ = z j ∧
    (z ∘ cycleShift j) ⟨t-1,by omega⟩ = z i := by
  refine ⟨by simp only [Function.comp_apply,cycleShift_zero],?_⟩
  change z (cycleShift j ⟨t-1,by omega⟩) = z i
  congr 1
  apply Fin.ext
  change (if j.val+(t-1)<t then j.val+(t-1) else j.val+(t-1)-t)=i.val
  have hj := j.isLt
  have hi := i.isLt
  split <;> omega

/-- A long cycle created by one added edge gives a path in the original graph.
No 2-connectivity hypothesis or endpoint-degree theorem is needed here. -/
theorem long_path_of_added_cycle (G : SimpleGraph V) (h : Nat) (hh : 3 ≤ h)
    (hf : CircumferenceLE G (h-1)) (x y : V) (hne : x ≠ y)
    (hna : ¬ G.Adj x y)
    {t : Nat} (ht : 0<t) (htbig : h ≤ t) (z : Fin t → V)
    (hz : CycleSequence (addMissingEdge G x y hne) ht z) :
    ∃ p : Fin t → V, PathSequence G p ∧ p ⟨0,ht⟩=x ∧ p ⟨t-1,by omega⟩=y := by
  classical
  have hbad : ∃ i j : Fin t,
      (i.val+1=j.val ∨ (i.val+1=t ∧ j.val=0)) ∧ ¬ G.Adj (z i) (z j) := by
    by_contra hn
    push_neg at hn
    apply hf t ht (by omega)
    refine ⟨z,⟨hz.1.1,?_⟩,?_⟩
    · intro i j hij
      exact hn i j (Or.inl hij)
    · exact hn ⟨t-1,by omega⟩ ⟨0,ht⟩ (Or.inr ⟨by change t-1+1=t; omega,rfl⟩)
  obtain ⟨i,j,hij,hbad⟩ := hbad
  have hab := cycle_adjacency _ ht z hz i j hij
  change G.Adj (z i) (z j) ∨
      (z i=x ∧ z j=y) ∨ (z i=y ∧ z j=x) at hab
  have hor := hab.resolve_left hbad
  let q := z ∘ cycleShift j
  have hq := cycleSequence_rotate _ ht z hz j
  have he := rotated_missing_closure G ht z i j hij
  have hfq : q ⟨0,ht⟩=z j := he.1
  have hlq : q ⟨t-1,by omega⟩=z i := he.2
  have hpath : PathSequence G q := by
    refine ⟨hq.1.1,?_⟩
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have hnew := hq.1.2 a b hab
    change G.Adj (q a) (q b) ∨
      (q a=x ∧ q b=y) ∨ (q a=y ∧ q b=x) at hnew
    rcases hnew with hG | hxy | hyx
    · exact hG
    · exfalso
      rcases hor with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · have ha' := hq.1.1 (hxy.1.trans (hlq.trans hi).symm)
        have hb' := hq.1.1 (hxy.2.trans (hfq.trans hj).symm)
        have ha'' := congrArg Fin.val ha'
        have hb'' := congrArg Fin.val hb'
        change a.val=t-1 at ha''
        change b.val=0 at hb''
        omega
      · have ha' := hq.1.1 (hxy.1.trans (hfq.trans hj).symm)
        have hb' := hq.1.1 (hxy.2.trans (hlq.trans hi).symm)
        have ha'' := congrArg Fin.val ha'
        have hb'' := congrArg Fin.val hb'
        change a.val=0 at ha''
        change b.val=t-1 at hb''
        omega
    · exfalso
      rcases hor with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · have ha' := hq.1.1 (hyx.1.trans (hfq.trans hj).symm)
        have hb' := hq.1.1 (hyx.2.trans (hlq.trans hi).symm)
        have ha'' := congrArg Fin.val ha'
        have hb'' := congrArg Fin.val hb'
        change a.val=0 at ha''
        change b.val=t-1 at hb''
        omega
      · have ha' := hq.1.1 (hyx.1.trans (hlq.trans hi).symm)
        have hb' := hq.1.1 (hyx.2.trans (hfq.trans hj).symm)
        have ha'' := congrArg Fin.val ha'
        have hb'' := congrArg Fin.val hb'
        change a.val=t-1 at ha''
        change b.val=0 at hb''
        omega
  rcases hor with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · refine ⟨q ∘ reverseIndex,pathSequence_reverse G q hpath,?_,?_⟩
    · change q (reverseIndex ⟨0,ht⟩)=x
      have he' : reverseIndex (⟨0,ht⟩ : Fin t)=⟨t-1,by omega⟩ := by
        apply Fin.ext
        change t-1-0=t-1
        omega
      rw [he',hlq,hi]
    · change q (reverseIndex ⟨t-1,by omega⟩)=y
      have he' : reverseIndex (⟨t-1,by omega⟩ : Fin t)=⟨0,ht⟩ := by
        apply Fin.ext
        change t-1-(t-1)=0
        omega
      rw [he',hfq,hj]
  · exact ⟨q,hpath,hfq.trans hj,hlq.trans hi⟩

/-- Saturation itself is a consequence of finiteness, not an axiom. -/
theorem exists_long_nonedge_supergraph (G : SimpleGraph V) (h : Nat) (hh : 3 ≤ h)
    (hf : CircumferenceLE G (h-1)) :
    ∃ H : SimpleGraph V, G ≤ H ∧ CircumferenceLE H (h-1) ∧ LongNonedges H h := by
  classical
  letI : Finite (SimpleGraph V) := Finite.of_injective
    (fun K : SimpleGraph V => K.Adj) (by
      intro A B he
      ext a b
      change A.Adj = B.Adj at he
      rw [he])
  obtain ⟨H,hGH,hmax⟩ := Finite.exists_le_maximal
    (p := fun K : SimpleGraph V => CircumferenceLE K (h-1)) hf
  refine ⟨H,hGH,hmax.1,?_⟩
  intro x y hne hna
  let K := addMissingEdge H x y hne
  have hHK : H ≤ K := le_addMissingEdge H x y hne
  have hK : ¬ CircumferenceLE K (h-1) := by
    intro hfree
    have hKH : K ≤ H := hmax.2 hfree hHK
    have ha : K.Adj x y := Or.inr (Or.inl ⟨rfl,rfl⟩)
    exact hna (hKH ha)
  unfold CircumferenceLE at hK
  push_neg at hK
  obtain ⟨t,ht,htlong,z,hz⟩ := hK
  have hbig : h ≤ t := by omega
  obtain ⟨p,hp,hx,hy⟩ := long_path_of_added_cycle H h hh hmax.1 x y hne hna ht hbig z hz
  exact ⟨t,ht,p,hbig,hp,hx,hy⟩

end
#print axioms le_addMissingEdge
#print axioms pathSequence_mono_graph
#print axioms circumference_mono_graph
#print axioms rotated_missing_closure
#print axioms long_path_of_added_cycle
#print axioms exists_long_nonedge_supergraph
end Erdos580.Target35Kernel
