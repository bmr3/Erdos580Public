"""Produce rooted layout witnesses for all Lemma 3.3 tests.
The Lean checker verifies both rooted layouts and every structural premise."""
from pathlib import Path
import networkx as nx
out=Path("GeneratedExceptional")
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
        C=set(g)-L
        col={v:d%2 for v,d in nx.single_source_shortest_path_length(g,0).items()}
        rows=[]
        for i in [0,1]:
            P={v for v in C if col[v]==i}
            a,b=len(P),len(C-P)
            W=[v for v in C-P if any(u in L for u in g[v])]
            if len(W)!=1 or min(a,b)<2: continue
            w=W[0]
            par=[v for v in g[w] if v in C]
            if len(par)!=1: continue
            p=par[0]
            J=set(g[w])&L
            D=a+len(J)-1
            assert p in P and J and all(set(g[v])<=P for v in L-J)
            def layout(S,root):
                H=g.subgraph(S)
                order=list(nx.bfs_tree(H,root))
                assert len(order)==len(S)
                assert all(sum(H.has_edge(v,u) for u in order[:j])<=1 for j,v in enumerate(order))
                return "⟨"+",".join([arr(order),edges(H,order),
                    arr("false" if v in P else "true" for v in order),
                    fs(S),fs(P),"0","0","0"])+"⟩"
            rows.append("⟨"+",".join([fs(C),fs(P),fs(J),str(w),str(p),
              str(a),str(b),str(D),layout(C,w),layout(C-{w},p)])+"⟩")
        total+=len(rows)
        expr.append("("+edges(g,list(range(k)))+",["+ ",".join(rows)+"])")
    lines=["import Erdos580.RootedWitness","namespace Erdos580.GeneratedExceptional","open Erdos580.Screening",
        "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    for j in range(0,len(expr),32):
        n=j//32
        lines += [f"def rows{k}_{n} : Array (Edges × List (ExceptionalRow {k})) := "+arr(expr[j:j+32]),
          f"theorem check{k}_{n} : ∀ i : Fin rows{k}_{n}.size, ExceptionalRowsOK rows{k}_{n}[i.val].1 rows{k}_{n}[i.val].2 := by native_decide",
          f"#print axioms check{k}_{n}"]
    lines.append("end Erdos580.GeneratedExceptional")
    (out/f"Order{k}.lean").write_text("\n".join(lines)+"\n")
    print(f"Order {k}: {total} cumulative exceptional-parent witnesses")
