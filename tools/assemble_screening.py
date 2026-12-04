"""Join the accepted batch theorems; certify labeled edge equality in Lean.
Python only emits the index of each batch. Lean proves every link."""
from pathlib import Path
import networkx as nx
out=Path("GeneratedJoined")
out.mkdir(exist_ok=True)
prefixes=["GeneratedFullScreen","GeneratedRelative","GeneratedOneLeaf","GeneratedExceptional"]
for k in range(2,14):
    count=sum(1 for _ in nx.nonisomorphic_trees(k))
    chunks=(count+31)//32
    lines=["import JoinedScreening","import GeneratedEquality.All"]
    lines += [f"import {p}.Order{k}" for p in prefixes]
    lines += ["namespace Erdos580.GeneratedJoined","open Erdos580.Screening",
              "open Erdos580.GeneratedEquality","set_option maxRecDepth 8192",
              "set_option maxHeartbeats 0"]
    names=[]
    for j in range(chunks):
        f=f"Erdos580.GeneratedFullScreen.rows{k}_{j}"
        r=f"Erdos580.GeneratedRelative.rows{k}_{j}"
        b=f"Erdos580.GeneratedRelative.base{k}_{j}"
        o=f"Erdos580.GeneratedOneLeaf.rows{k}_{j}"
        e=f"Erdos580.GeneratedExceptional.rows{k}_{j}"
        for lab,data in [("rel",r),("base",b),("one",o),("exc",e)]:
            lines.append(f"theorem align_{lab}{k}_{j} : Aligned {f} {data} := by native_decide")
        name=f"screened{k}_{j}"
        names.append(name)
        lines += [
          f"theorem {name} : ∀ es ∈ batchEdges {f}, ScreenedEdge {k} es := by",
          f"  exact screened_batch (by decide) (by decide) {f} {r} {b} {o} {e}",
          "    "+" ".join(f"align_{lab}{k}_{j}" for lab in ["rel","base","one","exc"]),
          f"    Erdos580.GeneratedFullScreen.check{k}_{j} Erdos580.GeneratedRelative.check{k}_{j}",
          f"    Erdos580.GeneratedRelative.basecheck{k}_{j} Erdos580.GeneratedOneLeaf.check{k}_{j}",
          f"    Erdos580.GeneratedExceptional.check{k}_{j}",
          f"#print axioms {name}"]
    edge_terms=[f"batchEdges Erdos580.GeneratedFullScreen.rows{k}_{j}" for j in range(chunks)]
    # Define named suffixes, with exactly the same association in the
    # data and in the theorem. Explicit arguments avoid unification
    # guessing a split of a reduced list of thousands of edges.
    for j in reversed(range(chunks)):
        tail=f"joinedSuffix{k}_{j}"
        thm=f"screenedSuffix{k}_{j}"
        if j==chunks-1:
            lines += [f"def {tail} : List Edges := {edge_terms[j]}",
                      f"theorem {thm} : ∀ es ∈ {tail}, ScreenedEdge {k} es := {names[j]}"]
        else:
            next_tail=f"joinedSuffix{k}_{j+1}"
            next_thm=f"screenedSuffix{k}_{j+1}"
            lines += [f"def {tail} : List Edges := {edge_terms[j]} ++ {next_tail}",
                      f"theorem {thm} : ∀ es ∈ {tail}, ScreenedEdge {k} es := by",
                      f"  exact screened_append (a := {edge_terms[j]}) (b := {next_tail}) {names[j]} {next_thm}"]
    lines += [f"def joinedEdges{k} : List Edges := joinedSuffix{k}_0"]
    lines += [
       f"theorem all_screened{k} : ∀ es ∈ joinedEdges{k}, ScreenedEdge {k} es := screenedSuffix{k}_0",
       f"theorem same_edges{k} : joinedEdges{k} = List.ofFn (fun i : Fin es{k}.size => es{k}[i.val]) := by native_decide",
       f"#print axioms all_screened{k}",
       f"#print axioms same_edges{k}",
       "end Erdos580.GeneratedJoined"]
    (out/f"Order{k}.lean").write_text("\n".join(lines)+"\n")
lines=[f"import GeneratedJoined.Order{k}" for k in range(2,14)]
lines += ["namespace Erdos580.GeneratedJoined","open Erdos580.Screening Erdos580.GeneratedEquality",
          "open Erdos580.GraphConnection","set_option maxRecDepth 8192","set_option maxHeartbeats 0",
          "def joinedEdges : Nat → List Edges",
          *[f"  | {k} => joinedEdges{k}" for k in range(2,14)],"  | _ => []",
          "theorem normalized_residual_through13 {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)",
          "    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card = k)",
          "    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)",
          "    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)",
          "    (T : SimpleGraph (Fin k)) (hT : T.IsTree) (hfree : ¬ Contains G T) :",
          "    ∃ es ∈ joinedEdges k, Nonempty (T ≃g pattern k es) ∧",
          "      let m := edgeCount (G.induce (high G k : Set (Fin (2*k))))",
          "      (∃ c : Option (CoreRow k), m ∈ finalRowCases es c) ∧",
          "      (m ∈ residual 0 k es ∨ pathLike k es = true) ∧",
          "      diameterAtMost5 k es = false := by",
          "  have hcases : "+" ∨ ".join(f"k={k}" for k in range(2,14))+" := by omega",
          "  rcases hcases with "+" | ".join(["rfl"]*12)]
for k in range(2,14):
    lines += [f"  · change ∃ es ∈ joinedEdges{k}, _",
              f"    exact screened_of_coverage es{k} cover{k} joinedEdges{k} same_edges{k} all_screened{k} G hL hdeg hind T hT hfree"]
lines += ["#print axioms normalized_residual_through13","end Erdos580.GeneratedJoined"]
(out/"All.lean").write_text("\n".join(lines)+"\n")
