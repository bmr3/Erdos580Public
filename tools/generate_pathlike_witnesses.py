"""Check the path/one-branch shortcut on the actual representatives."""
from pathlib import Path
import networkx as nx
out=Path("GeneratedPathLike")
out.mkdir(exist_ok=True)
def arr(xs): return "#["+",".join(map(str,xs))+"]"
def edge_expr(g):
    return "["+",".join(f"({a},{b})" for a,b in sorted(tuple(sorted(e)) for e in g.edges()))+"]"
def fs(s): return "{"+",".join(map(str,sorted(s)))+"}"
total=0
for k in range(2,14):
    rows=[]
    for g in nx.nonisomorphic_trees(k):
        g=nx.convert_node_labels_to_integers(g,ordering="sorted")
        leaves={v for v in g if g.degree(v)==1}
        branch=[v for v in g if g.degree(v)>2]
        flag=not branch or (len(branch)==1 and len(leaves)-2<=len(leaves&set(g[branch[0]])))
        es=edge_expr(g)
        if not flag:
            rows.append("("+es+",none)")
            continue
        # A diametral path contains the at most two long arms.
        P=max((p for a in g for p in nx.single_source_shortest_path(g,a).values()),key=len)
        p=branch[0] if branch else P[0]
        A=set(P)
        assert p in A and all(set(g[x])=={p} for x in set(g)-A)
        idx={v:i for i,v in enumerate(P)}
        assert all(abs(idx[u]-idx[v])==1 for u,v in g.subgraph(A).edges())
        rows.append("("+es+",some ⟨"+",".join([fs(A),str(p),str(len(P)),arr(idx.get(v,0) for v in range(k))])+"⟩)")
        total+=1
    lines=["import Erdos580.PathLikeWitness","namespace Erdos580.GeneratedPathLike",
           "open Erdos580.Screening","set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    for i in range(0,len(rows),32):
        j=i//32
        name=f"rows{k}_{j}"
        lines += [f"def {name} : Array (Edges × Option (PathRow {k})) := "+arr(rows[i:i+32]),
                  f"theorem check{k}_{j} : ∀ i : Fin {name}.size, PathShapeOK {name}[i.val].1 {name}[i.val].2 := by native_decide",
                  f"#print axioms check{k}_{j}"]
    lines += ["end Erdos580.GeneratedPathLike"]
    (out/f"Order{k}.lean").write_text("\n".join(lines)+"\n")
    print(f"Order {k}: {total} cumulative path-like layout witnesses")
