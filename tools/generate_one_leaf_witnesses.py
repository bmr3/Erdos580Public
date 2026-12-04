"""Produce rooted layouts for Lemma 3.2 in both orientations."""
from pathlib import Path
import networkx as nx
out=Path("GeneratedOneLeaf")
out.mkdir(exist_ok=True)
def arr(xs): return "#["+",".join(map(str,xs))+"]"
def edges(g,order):
    inv={v:i for i,v in enumerate(order)}
    return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted((inv[x],inv[y]))) for x,y in g.edges()))+"]"
def fs(s): return "{"+",".join(map(str,sorted(s)))+"}" if s else "∅"
total=0
for k in range(2,14):
    expr=[]
    for g in nx.nonisomorphic_trees(k):
        g=nx.convert_node_labels_to_integers(g,ordering="sorted")
        L={v for v in g if g.degree(v)==1}
        col={v:d%2 for v,d in nx.single_source_shortest_path_length(g,0).items()}
        rows=[]
        for i in [0,1]:
            C={v for v in g if v not in L or col[v]==i}
            H=g.subgraph(C)
            high={v for v in C if col[v]==i}
            if min(len(high),len(C-high))<2: continue
            for swap in [False,True]:
                P=C-high if swap else high
                a,b=len(P),len(C-P)
                leaves=[v for v in P if H.degree(v)==1]
                if not leaves: continue
                w=min(leaves)
                p=next(iter(H[w]))
                S=C-{w}
                R=g.subgraph(S)
                order=list(nx.bfs_tree(R,p))
                assert len(order)==len(S)
                assert p not in P and all(set(g[v])<=high for v in set(g)-C)
                assert all(sum(R.has_edge(v,u) for u in order[:j])<=1 for j,v in enumerate(order))
                root="⟨"+",".join([arr(order),edges(R,order),
                    arr("false" if v in P else "true" for v in order),fs(S),fs(P),"0","0","0"])+"⟩"
                rows.append("⟨"+",".join([fs(C),fs(P),str(w),str(p),str(a),str(b),
                    "true" if swap else "false",root])+"⟩")
        total+=len(rows)
        expr.append("("+edges(g,list(range(k)))+",["+ ",".join(rows)+"])")
    lines=["import Erdos580.RootedWitness","namespace Erdos580.GeneratedOneLeaf","open Erdos580.Screening",
        "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    for j in range(0,len(expr),32):
        n=j//32
        lines += [f"def rows{k}_{n} : Array (Edges × List (OneLeafRow {k})) := "+arr(expr[j:j+32]),
          f"theorem check{k}_{n} : ∀ i : Fin rows{k}_{n}.size, OneLeafRowsOK rows{k}_{n}[i.val].1 rows{k}_{n}[i.val].2 := by native_decide",
          f"#print axioms check{k}_{n}"]
    lines.append("end Erdos580.GeneratedOneLeaf")
    (out/f"Order{k}.lean").write_text("\n".join(lines)+"\n")
    print(f"Order {k}: {total} cumulative one-leaf witnesses")
