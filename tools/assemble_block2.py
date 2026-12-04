"""Close the structural shortcut after the semantic screening proof.
Each path row is checked against the same labeled representative.
The final theorem does not assume any long path or supplied certificate."""
from pathlib import Path
import networkx as nx
out=Path("GeneratedBlock2")
out.mkdir(exist_ok=True)
expected={11:(2,2),12:(5,27),13:(65,221)}
for k in range(2,14):
    chunks=(sum(1 for _ in nx.nonisomorphic_trees(k))+31)//32
    lines=["import FinalScreening",f"import GeneratedJoined.Order{k}",f"import GeneratedPathLike.Order{k}",
           "namespace Erdos580.GeneratedBlock2",
           "open Erdos580.Screening Erdos580.GeneratedJoined Erdos580.GeneratedEquality",
           "open Erdos580.GraphConnection","set_option maxRecDepth 8192","set_option maxHeartbeats 0"]
    for j in range(chunks):
        f=f"Erdos580.GeneratedFullScreen.rows{k}_{j}"
        p=f"Erdos580.GeneratedPathLike.rows{k}_{j}"
        lines += [
            f"theorem path_align{k}_{j} : Aligned {f} {p} := by native_decide",
            f"theorem path_batch{k}_{j} : ∀ es ∈ batchEdges {f}, PathExcluded {k} es := by",
            f"  exact path_excluded_batch (by decide) {f} {p} path_align{k}_{j} Erdos580.GeneratedPathLike.check{k}_{j}"]
    for j in reversed(range(chunks)):
        f=f"batchEdges Erdos580.GeneratedFullScreen.rows{k}_{j}"
        tail=f"joinedSuffix{k}_{j}"
        name=f"path_suffix{k}_{j}"
        if j==chunks-1:
            lines.append(f"theorem {name} : ∀ es ∈ {tail}, PathExcluded {k} es := path_batch{k}_{j}")
        else:
            lines += [f"theorem {name} : ∀ es ∈ {tail}, PathExcluded {k} es := by",
                      f"  exact path_excluded_append (a := {f}) (b := joinedSuffix{k}_{j+1}) path_batch{k}_{j} path_suffix{k}_{j+1}"]
    a,b=expected.get(k,(0,0))
    lines += [
        f"theorem all_paths{k} : ∀ es ∈ joinedEdges{k}, PathExcluded {k} es := path_suffix{k}_0",
        f"theorem residual_count{k} : counts 0 {k} es{k} = ({a},{b}) := by native_decide",
        f"#print axioms all_paths{k}",f"#print axioms residual_count{k}",
        "end Erdos580.GeneratedBlock2"]
    (out/f"Order{k}.lean").write_text("\n".join(lines)+"\n")
lines=["import GeneratedJoined.All"]+[f"import GeneratedBlock2.Order{k}" for k in range(2,14)]
lines += ["namespace Erdos580.GeneratedBlock2",
          "open Erdos580.Screening Erdos580.GeneratedJoined Erdos580.GraphConnection",
          "set_option maxRecDepth 8192","set_option maxHeartbeats 0",
          "theorem all_paths_through13 {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)",
          "    (es : Edges) (h : es ∈ joinedEdges k) : PathExcluded k es := by",
          "  have hc : "+" ∨ ".join(f"k={k}" for k in range(2,14))+" := by omega",
          "  rcases hc with "+" | ".join(["rfl"]*12)]
for k in range(2,14):
    lines.append(f"  · exact all_paths{k} es h")
lines += [
    "/-- Block 2: every normalized counterexample belongs to the original",
    "250 residual pairs. This is a semantic implication for an arbitrary tree. -/",
    "theorem normalized_original_residual_through13 {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)",
    "    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card = k)",
    "    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)",
    "    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)",
    "    (T : SimpleGraph (Fin k)) (hT : T.IsTree) (hfree : ¬ Contains G T) :",
    "    ∃ es ∈ joinedEdges k, Nonempty (T ≃g pattern k es) ∧",
    "      edgeCount (G.induce (high G k : Set (Fin (2*k)))) ∈ residual 0 k es := by",
    "  obtain ⟨es,hes,⟨e⟩,hm,hr,hd⟩ := normalized_residual_through13 hk h13 G hL hdeg hind T hT hfree",
    "  refine ⟨es,hes,⟨e⟩,?_⟩",
    "  rcases hr with hr | hpath",
    "  · exact hr",
    "  · exact False.elim (hfree (contains_of_target_iso G T _ e",
    "      (all_paths_through13 hk h13 es hes G hL hind hpath)))",
    "#print axioms normalized_original_residual_through13",
    "/-- Concrete finite domain for the next block: one entry per target and core edge count. -/",
    "def originalResidualPairs (k : Nat) : List (Edges × Nat) :=",
    "  (joinedEdges k).flatMap (fun es => (residual 0 k es).map (fun m => (es,m)))",
    "theorem mem_originalResidualPairs {k : Nat} {es : Edges} {m : Nat} :",
    "    (es,m) ∈ originalResidualPairs k ↔ es ∈ joinedEdges k ∧ m ∈ residual 0 k es := by",
    "  constructor",
    "  · intro h",
    "    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp h",
    "    obtain ⟨b,hb,he⟩ := List.mem_map.mp hb",
    "    cases he",
    "    exact ⟨ha,hb⟩",
    "  · rintro ⟨he,hm⟩",
    "    exact List.mem_flatMap.mpr ⟨es,he,List.mem_map.mpr ⟨m,hm,rfl⟩⟩",
    "theorem normalized_original_pair_through13 {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)",
    "    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card = k)",
    "    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)",
    "    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)",
    "    (T : SimpleGraph (Fin k)) (hT : T.IsTree) (hfree : ¬ Contains G T) :",
    "    ∃ es : Edges, Nonempty (T ≃g pattern k es) ∧",
    "      (es, edgeCount (G.induce (high G k : Set (Fin (2*k))))) ∈ originalResidualPairs k := by",
    "  obtain ⟨es,he,hi,hm⟩ := normalized_original_residual_through13 hk h13 G hL hdeg hind T hT hfree",
    "  exact ⟨es,hi,mem_originalResidualPairs.mpr ⟨he,hm⟩⟩",
    "def allOriginalResidualPairs : List (Nat × (Edges × Nat)) :=",
    "  (List.range 14).flatMap (fun k => (originalResidualPairs k).map (fun p => (k,p)))",
    "theorem all_original_residual_pairs_count : allOriginalResidualPairs.length = 250 := by native_decide",
    "theorem all_original_residual_pairs_nodup : allOriginalResidualPairs.Nodup := by native_decide",
    "#print axioms mem_originalResidualPairs",
    "#print axioms normalized_original_pair_through13",
    "#print axioms all_original_residual_pairs_count",
    "#print axioms all_original_residual_pairs_nodup",
    "/-- No full-order normalized counterexample can occur below order 11.",
    "This uses the actual labeled list, not merely the total number of rows. -/",
    "theorem original_residual_empty_through10 (k : Nat) (hk : k ≤ 10) :",
    "    originalResidualPairs k = [] := by",
    "  interval_cases k <;> native_decide",
    "theorem normalized_full_order_contains_through10 {k : Nat} (hk : 2 ≤ k) (h10 : k ≤ 10)",
    "    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card = k)",
    "    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)",
    "    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)",
    "    (T : SimpleGraph (Fin k)) (hT : T.IsTree) : Contains G T := by",
    "  classical",
    "  by_contra hfree",
    "  obtain ⟨es,he,hm⟩ := normalized_original_pair_through13 hk (by omega) G hL hdeg hind T hT hfree",
    "  rw [original_residual_empty_through10 k h10] at hm",
    "  simp at hm",
    "theorem normalized_counterexample_order {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)",
    "    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card = k)",
    "    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)",
    "    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)",
    "    (T : SimpleGraph (Fin k)) (hT : T.IsTree) (hfree : ¬ Contains G T) :",
    "    k = 11 ∨ k = 12 ∨ k = 13 := by",
    "  by_contra h",
    "  have h10 : k ≤ 10 := by omega",
    "  exact hfree (normalized_full_order_contains_through10 hk h10 G hL hdeg hind T hT)",
    "#print axioms original_residual_empty_through10",
    "#print axioms normalized_full_order_contains_through10",
    "#print axioms normalized_counterexample_order",
    "end Erdos580.GeneratedBlock2"]
(out/"All.lean").write_text("\n".join(lines)+"\n")
