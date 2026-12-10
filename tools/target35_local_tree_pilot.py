"""Generate literal attachment-isomorphism proofs, without reducing
global inventory arrays in each adjacency decision. Python is untrusted.
The pilot covers all leaf attachments of three distinct actual sources."""
import argparse
from pathlib import Path
import networkx as nx

def signature(g):
    def rooted(v, p):
        return "("+"".join(sorted(rooted(w,v) for w in g[v] if w!=p))+")"
    return min(rooted(v,None) for v in g)

def trees(n):
    return [nx.convert_node_labels_to_integers(g,ordering="sorted")
            for g in nx.nonisomorphic_trees(n)]

def edges(g):
    return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted(e)) for e in g.edges()))+"]"

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--order",type=int,default=12)
    parser.add_argument("--full",action="store_true")
    args=parser.parse_args()
    k=args.order
    n=k-1
    xs,ys=trees(n),trees(k)
    index={signature(g):i for i,g in enumerate(ys)}
    assert len(index)==len(ys)
    chosen=list(range(len(xs))) if args.full else [0,len(xs)//2,len(xs)-1]
    out=Path("GeneratedLocalTrees")
    out.mkdir(exist_ok=True)
    for i in chosen:
        src=xs[i]
        name=f"source{n}_{i}"
        lines=[f"import GeneratedTrees.Level{n}",f"import GeneratedTrees.Level{k}",
               "import Target35Kernel.LocalTreeCoverage",
               "namespace Erdos580.GeneratedTrees",
               "open Erdos580 Erdos580.GraphConnection Erdos580.Target35Kernel",
               "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
               f"def {name}Edges : List (Nat × Nat) := {edges(src)}",
               f"def {name}Index : Fin level{n}.size := ⟨{i},by decide +kernel⟩"]
        targets={}
        proofs=[]
        for p in range(n):
            h=src.copy()
            h.add_edge(p,n)
            j=index[signature(h)]
            dst=ys[j]
            m=dict(nx.algorithms.isomorphism.tree_isomorphism(h,dst))
            assert set(m)==set(range(k)) and len(set(m.values()))==k
            assert {tuple(sorted((m[u],m[v]))) for u,v in h.edges()}=={tuple(sorted(e)) for e in dst.edges()}
            target=f"{name}Target{j}"
            if j not in targets:
                targets[j]=target
                lines += [f"def {target} : List (Nat × Nat) := {edges(dst)}",
                    f"theorem {target}_mem : pattern {k} {target} ∈ levelGraphs {k} level{k} := by",
                    f"  exact level_member_of_lookup {k} level{k} ⟨{j},by decide +kernel⟩ {target} (by decide +kernel)",
                    f"#print axioms {target}_mem"]
            row="#["+",".join(str(m[u]) for u in range(k))+"]"
            lemma=f"{name}_attach{p}"
            lines += [f"theorem {lemma} : Nonempty (attachLeaf (pattern {n} {name}Edges) ({p} : Fin {n}) ≃g pattern {k} {target}) := by",
                f"  exact attachmentIso_sound {n} {name}Edges {target} {p} {row} (by decide +kernel)",
                f"#print axioms {lemma}"]
            proofs.append((target,lemma))
        lines += [f"theorem {name}_covered : SourceCoverage {n} level{n} level{k} {name}Index := by",
                  f"  apply source_coverage_of_literal {n} level{n} level{k} {name}Index {name}Edges (by decide +kernel)",
                  "  intro p","  fin_cases p"]
        for target,lemma in proofs:
            lines.append(f"  · exact ⟨pattern {k} {target}, {target}_mem, {lemma}⟩")
        lines += [f"#print axioms {name}_covered","end Erdos580.GeneratedTrees"]
        (out/f"Source{i}.lean").write_text("\n".join(lines)+"\n")
    print(f"Generated {len(chosen)} actual sources and {n*len(chosen)} literal attachment maps; not verified yet")

if __name__=="__main__":
    main()
