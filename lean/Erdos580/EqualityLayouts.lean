import Erdos580.EqualityRegularity
import Erdos580.EqualityOrdered
import Erdos580.GraphConnection
import Erdos580.TreeReduction

namespace Erdos580.Equality
open GraphConnection
open scoped BigOperators

/-- Every noninitial vertex has a predecessor. This finite condition
is sufficient for connectivity, independently of any external generator. -/
def EarlierConnected {a : Nat} (A : SimpleGraph (Fin a)) : Prop :=
  ∀ x : Fin a, 0 < x.val → ∃ y : Fin a, y.val < x.val ∧ A.Adj y x

theorem connected_of_earlier {a : Nat} (A : SimpleGraph (Fin a))
    (ha : 0<a) (h : EarlierConnected A) : A.Connected := by
  let root : Fin a := ⟨0,ha⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable A).mpr
  refine ⟨root,?_⟩
  have go : ∀ n : Nat, ∀ x : Fin a, x.val=n → A.Reachable root x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases hz : n=0
      · have he : x=root := Fin.ext (hx.trans hz)
        rw [he]
      · obtain ⟨y,hy,hadj⟩ := h x (by omega)
        exact (ih y.val (by omega) y rfl).trans hadj.reachable
  exact fun x => go x.val x rfl

/-- Transfer terminal-branch regularity to a concrete tree.
Connectivity of the core is checked by a finite ordering; acyclicity
is inherited from the original tree via its certified isomorphism. -/
theorem regular_of_terminal_layout {n a s : Nat}
    (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (A : SimpleGraph (Fin a)) (r : Fin a)
    (ha : 2≤a) (hs : 0<s)
    (hconn : EarlierConnected A) (e : terminalBranch A r s ≃g T)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 0<Fintype.card V)
    (heq : 2*G.edgeSet.ncard=(n-2)*Fintype.card V)
    (hfree : ¬ Contains G T) :
    ∀ b, (neighbors G b).card=n-2 := by
  classical
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum,Fintype.card_fin] at hcard
  have hsize : a+s-1=n-2 := by omega
  let f : A →g T :=
    { toFun := fun x => e (Sum.inl (Sum.inl x))
      map_rel' := by
        intro x y hxy
        exact e.toHom.map_adj (show (terminalBranch A r s).Adj
          (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) from hxy) }
  have hfi : Function.Injective f := by
    intro x y h
    have he := e.injective h
    simpa using he
  have hA : A.IsTree :=
    ⟨connected_of_earlier A (by omega) hconn,hT.IsAcyclic.comap f hfi⟩
  have hfree' : ¬ Contains G (terminalBranch A r s) := by
    intro h
    exact hfree (contains_of_target_iso G T _ e.symm h)
  have heq' : 2*G.edgeSet.ncard=(Fintype.card (Fin a)+s-1)*Fintype.card V := by
    simpa only [Fintype.card_fin,hsize] using heq
  have h := regular_of_terminal_equality A r hA (by simpa using ha)
    G s hs hn heq' hfree'
  simpa only [Fintype.card_fin,hsize] using h

/-- A rooted star layout needs no terminal branch. The degree of
its center gives an embedding into every host with enough neighbors. -/
theorem star_contains_of_degree {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph (Fin (n+1))) (p : Fin (n+1))
    (hstar : ∀ u v, T.Adj u v → u=p ∨ v=p)
    (G : SimpleGraph V) (b : V) (hd : n≤(neighbors G b).card) :
    Contains G T := by
  classical
  let N := neighbors G b
  let e := Fintype.equivFin (↥N)
  have hcard : Fintype.card (↥N)=N.card := Fintype.card_coe _
  let g : Fin n → V := fun i => (e.symm (Fin.castLE (hd.trans (le_of_eq hcard.symm)) i)).val
  have hg : ∀ i, g i ∈ N := fun i => (e.symm (Fin.castLE (hd.trans (le_of_eq hcard.symm)) i)).property
  have hgi : Function.Injective g := by
    intro i j he
    exact Fin.castLE_injective _ (e.symm.injective (Subtype.ext he))
  let f : Option (Fin n) → V := fun x => match x with
    | none => b
    | some i => g i
  have hf : Function.Injective f := by
    intro u v he
    cases u <;> cases v
    · rfl
    · exact False.elim (((mem_neighbors_iff G b _).mp (hg _)).ne he)
    · exact False.elim (((mem_neighbors_iff G b _).mp (hg _)).ne he.symm)
    · exact congrArg some (hgi he)
  let j := finSuccEquiv' p
  have hp : j p=none := by simp [j,finSuccEquiv']
  refine ⟨f ∘ j,hf.comp j.injective,?_⟩
  intro u v huv
  rcases hstar u v huv with hu | hv
  · subst u
    change G.Adj (f (j p)) (f (j v))
    rw [hp]
    cases he : j v with
    | none => exact False.elim (huv.ne (j.injective (hp.trans he.symm)))
    | some i => exact (mem_neighbors_iff G b _).mp (hg i)
  · subst v
    change G.Adj (f (j u)) (f (j p))
    rw [hp]
    cases he : j u with
    | none => exact False.elim (huv.ne (j.injective (he.trans hp.symm)))
    | some i => exact G.symm ((mem_neighbors_iff G b _).mp (hg i))

theorem regular_of_star_layout {n : Nat} (hn : 0<n)
    (T : SimpleGraph (Fin (n+1))) (p : Fin (n+1))
    (hstar : ∀ u v, T.Adj u v → u=p ∨ v=p)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (heq : 2*G.edgeSet.ncard=(n-1)*Fintype.card V)
    (hfree : ¬ Contains G T) :
    ∀ b, (neighbors G b).card=n-1 := by
  classical
  have hmax : ∀ b, (neighbors G b).card≤n-1 := by
    intro b
    by_contra h
    exact hfree (star_contains_of_degree T p hstar G b (by omega))
  have hsum : (∑ v : V, (neighbors G v).card) =
      (n-1)*Fintype.card V := by
    simp only [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    rw [G.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card,
      ← Nat.card_eq_fintype_card]
    exact heq
  intro b
  apply le_antisymm (hmax b)
  by_contra hb
  have hlt : (∑ v : V, (neighbors G v).card) < ∑ v : V, (n-1) :=
    Finset.sum_lt_sum (fun v _ => hmax v) ⟨b,Finset.mem_univ _,by omega⟩
  have hconst : (∑ v : V, (n-1))=(n-1)*Fintype.card V := by simp [Nat.mul_comm]
  rw [hsum,hconst] at hlt
  exact (Nat.lt_irrefl _) hlt

/-- A layout checker: both adjacency directions, bijectivity, and
the connectivity ordering of the terminal core are verified. -/
def terminalMap {n a s : Nat} (hn : 0<n) (row : Array Nat) :
    (Fin a ⊕ Fin 1) ⊕ Fin s → Fin n :=
  fun u => ⟨(row[(match u with
    | Sum.inl (Sum.inl i) => i.val
    | Sum.inl (Sum.inr _) => a
    | Sum.inr i => a+1+i.val)]?.getD 0) % n, Nat.mod_lt _ hn⟩

instance terminalPatternDecidable {a : Nat} (es : List (Nat × Nat))
    (r : Fin a) (s : Nat) : DecidableRel (terminalBranch (pattern a es) r s).Adj := by
  rintro ((u | u) | u) ((v | v) | v) <;>
    simp only [terminalBranch,Erdos548.attachLeaves] <;> infer_instance

def TerminalOK {n a s : Nat} (hn : 0<n) (es core : List (Nat × Nat))
    (r : Fin a) (row : Array Nat) : Prop :=
  let f := terminalMap (a:=a) (s:=s) hn row
  (∀ u v, f u=f v → u=v) ∧ (∀ v, ∃ u, f u=v) ∧
  (∀ u v, (terminalBranch (pattern a core) r s).Adj u v ↔
    (pattern n es).Adj (f u) (f v)) ∧ EarlierConnected (pattern a core)

instance terminalOKDecidable {n a s : Nat} (hn : 0<n)
    (es core : List (Nat × Nat)) (r : Fin a) (row : Array Nat) :
    Decidable (TerminalOK (s:=s) hn es core r row) := by
  unfold TerminalOK EarlierConnected
  infer_instance

theorem terminalOK_sound {n a s : Nat} (hn : 0<n) (es core : List (Nat × Nat))
    (r : Fin a) (row : Array Nat)
    (h : TerminalOK (s:=s) hn es core r row) :
    Nonempty (terminalBranch (pattern a core) r s ≃g pattern n es) ∧
      EarlierConnected (pattern a core) := by
  let f := terminalMap (a:=a) (s:=s) hn row
  have hf : Function.Bijective f := ⟨fun u v h' => h.1 u v h',h.2.1⟩
  let e : terminalBranch (pattern a core) r s ≃g pattern n es :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := fun {u v} => (h.2.2.1 u v).symm }
  exact ⟨⟨e⟩,h.2.2.2⟩

#print axioms connected_of_earlier
#print axioms regular_of_terminal_layout
#print axioms star_contains_of_degree
#print axioms regular_of_star_layout
#print axioms terminalOK_sound
end Erdos580.Equality
