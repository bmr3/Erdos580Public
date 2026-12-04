"""Generate the final equality theorem from *checked* coverage and layout rows.
Equality of the two independent edge tables is checked in Lean, not assumed."""
from pathlib import Path
out=Path("GeneratedEquality")
imports=["import Erdos580.EqualityAssembly", "import Erdos580.ExactDensity", "import GeneratedTrees.All"]
imports += [f"import GeneratedEquality.Order{n}" for n in range(2,14)]
lines=imports+["namespace Erdos580.GeneratedEquality",
    "open Erdos580.Equality Erdos580.GeneratedTrees",
    "set_option maxRecDepth 4096", "set_option maxHeartbeats 4000000"]
for n in range(2,14):
    lines += [
      f"theorem same_rows{n} : level{n} = es{n} := by native_decide",
      f"theorem cover{n} : CoversRows {n} es{n} := by",
      f"  apply coversRows_of_treeCover representatives {n} es{n}",
      f"  · exact complete_through13 {n} (by decide) (by decide)",
      f"  · rw [reps_eq{n},same_rows{n}]",
      "    rfl"]
lines += [
 "theorem equality_fin_through13 {n : Nat} (h2 : 2≤n) (h13 : n≤13)",
 "    (T : SimpleGraph (Fin n)) (hT : T.IsTree)",
 "    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)",
 "    (hn : 0<Fintype.card V)",
 "    (heq : 2*G.edgeSet.ncard=(n-2)*Fintype.card V)",
 "    (hfree : ¬ Contains G T) :",
 "    (∀ v, (neighbors G v).card=n-2) ∧",
 "      ((¬ ∃ p : Fin n, ∀ u v, T.Adj u v → u=p ∨ v=p) →",
 "        ∀ x y z, G.Adj x y → G.Adj y z → x≠z → G.Adj x z) := by",
 "  have hc : "+" ∨ ".join(f"n={n}" for n in range(2,14))+" := by omega",
 "  rcases hc with "+" | ".join(["rfl"]*12)]
for n in range(2,14):
    lines.append(f"  · exact equality_of_covered_layout_table (by decide) es{n} rs{n} cover{n} equality_layouts{n} T hT G hn heq hfree")
lines += [
 "theorem equality_through13 {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]",
 "    (T : SimpleGraph W) (hT : T.IsTree) (G : SimpleGraph V)",
 "    (h2 : 2≤Fintype.card W) (h13 : Fintype.card W≤13)",
 "    (hn : 0<Fintype.card V)",
 "    (heq : 2*G.edgeSet.ncard=(Fintype.card W-2)*Fintype.card V)",
 "    (hfree : ¬ Contains G T) :",
 "    (∀ v, (neighbors G v).card=Fintype.card W-2) ∧",
 "      ((¬ ∃ p, ∀ u v, T.Adj u v → u=p ∨ v=p) →",
 "        ∀ x y z, G.Adj x y → G.Adj y z → x≠z → G.Adj x z) := by",
 "  apply equality_transport_from_fin T hT G hfree",
 "  intro Q hQ hno",
 "  exact equality_fin_through13 h2 h13 Q hQ G hn heq hno",
 "",
 "theorem clique_partition_through13 {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]",
 "    (T : SimpleGraph W) (hT : T.IsTree) (G : SimpleGraph V)",
 "    (h2 : 2≤Fintype.card W) (h13 : Fintype.card W≤13)",
 "    (hn : 0<Fintype.card V)",
 "    (heq : 2*G.edgeSet.ncard=(Fintype.card W-2)*Fintype.card V)",
 "    (hfree : ¬ Contains G T)",
 "    (hstar : ¬ ∃ p, ∀ u v, T.Adj u v → u=p ∨ v=p) :",
 "    ∃ C : Finset (Finset V),",
 "      (C : Set (Finset V)).PairwiseDisjoint id ∧ C.biUnion id = Finset.univ ∧",
 "      (∀ A ∈ C, A.card=Fintype.card W-1) ∧",
 "      (∀ A ∈ C, ∀ x ∈ A, ∀ y ∈ A, x≠y → G.Adj x y) ∧",
 "      (∀ A ∈ C, ∀ x ∈ A, ∀ y, y ∉ A → ¬ G.Adj x y) := by",
 "  obtain ⟨hr,hl⟩ := equality_through13 T hT G h2 h13 hn heq hfree",
 "  have h := uniform_clique_partition_of_no_inducedP3 G (Fintype.card W-2) hr (hl hstar)",
 "  have he : Fintype.card W-2+1=Fintype.card W-1 := by omega",
 "  simpa only [he] using h",
 "#print axioms equality_fin_through13",
 "#print axioms equality_through13",
 "#print axioms clique_partition_through13",
 "end Erdos580.GeneratedEquality"]
lines[-1:-1] = "\n/-- Discharge the explicit equality interface for every tree in the\nrange needed by Target27. -/\ntheorem regularEquality_through13 {W V : Type} [Fintype W] [Fintype V]\n    [DecidableEq V] (T : SimpleGraph W) (hT : T.IsTree)\n    (h2 : 2≤Fintype.card W) (h13 : Fintype.card W≤13)\n    (G : SimpleGraph V) : RegularEquality G T := by\n  intro heq hfree v\n  have hn : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩\n  rw [edgeCount_eq_ncard] at heq\n  exact (equality_through13 T hT G h2 h13 hn heq hfree).1 v\n\n/-- Divisibility is the only extra premise needed to exclude equality\nfor a nonstar induced core whose size does not divide the host order. -/\ntheorem strict_density_through13_of_nondvd {W V : Type}\n    [Fintype W] [Fintype V] [DecidableEq V]\n    (T : SimpleGraph W) (hT : T.IsTree)\n    (h2 : 2≤Fintype.card W) (h13 : Fintype.card W≤13)\n    (G : SimpleGraph V) (hn : 0<Fintype.card V)\n    (hfree : ¬ Contains G T)\n    (hstar : ¬ ∃ p, ∀ u v, T.Adj u v → u=p ∨ v=p)\n    (hnd : ¬ (Fintype.card W-1) ∣ Fintype.card V) :\n    2*edgeCount G < (Fintype.card W-2)*Fintype.card V := by\n  have hb := tree_free_edge_bound T hT h2 G hn hfree\n  rw [edgeCount_eq_ncard]\n  by_contra hnlt\n  have heq : 2*G.edgeSet.ncard=(Fintype.card W-2)*Fintype.card V := by omega\n  obtain ⟨hr,hl⟩ := equality_through13 T hT G h2 h13 hn heq hfree\n  have hd := order_dvd_of_no_inducedP3 G (Fintype.card W-2) hr (hl hstar)\n  have he : Fintype.card W-2+1=Fintype.card W-1 := by omega\n  rw [he] at hd\n  exact hnd hd\n\n/-- The strict lower endpoint is now obtained without an equality\nhypothesis on the particular host. -/\ntheorem lower_m_through13 (k m : Nat) (hk : 2≤k) (h13 : k≤13)\n    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin k))\n    (hT : T.IsTree) (hfree : ¬ Contains G T)\n    (hcount : m+edgeCount G=k*k)\n    (hx : ∃ x, k ≤ (neighbors G x).card) : 2 * k + 1 ≤ m :=\n  lower_m_of_regular_equality k m hk G T hT hfree hcount hx\n    (regularEquality_through13 T hT (by simpa using hk) (by simpa using h13) G)\n\n/-- Exact Lemma 4.1 in the required finite range. The equality\ninterface is discharged by the assembled Riordan--Scott result. -/\ntheorem external_degree_cap_through13 {V W : Type} [Fintype V]\n    [DecidableEq V] [Fintype W] [DecidableEq W]\n    (G : SimpleGraph V) (T : SimpleGraph W)\n    (A : Finset W) (L : Finset V) (s : V) (hs : s ∉ L)\n    (parent : W → W) (lam : Nat)\n    (hparent : ∀ x, x ∉ A → parent x ∈ A ∧ ∀ y, T.Adj x y → y=parent x)\n    (hleaves : ∀ p ∈ A, (Finset.univ.filter\n      (fun x => x ∉ A ∧ parent x=p)).card ≤ lam)\n    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)\n    (hF : (T.induce (A : Set W)).IsTree) (hf : 2≤A.card)\n    (hf13 : A.card≤13)\n    (hfree : ¬ Contains G T)\n    (hbase : cutDegree G L s ≤ L.card-1) :\n    cutDegree G L s ≤ min (L.card-1)\n      (max (A.card-1+lam)\n        (((L.card+1)*(A.card-2)+1)/2-edgeCount (G.induce (L : Set V)))-1) := by\n  exact external_degree_cap_of_regular_equality G T A L s hs parent lam\n    hparent hleaves hdeg hF hf hfree hbase\n    (regularEquality_through13 _ hF (by simpa using hf) (by simpa using hf13) _)\n\n#print axioms regularEquality_through13\n#print axioms strict_density_through13_of_nondvd\n#print axioms lower_m_through13\n#print axioms external_degree_cap_through13\n".splitlines()
(out/"All.lean").write_text("\n".join(lines)+"\n")
