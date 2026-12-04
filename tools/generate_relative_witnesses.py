"""Untrusted relative leaf witnesses for both degree tests; Lean checks all data."""
from pathlib import Path
import networkx as nx
out=Path("GeneratedRelative")
out.mkdir(exist_ok=True)
def arr(xs): return "#["+",".join(map(str,xs))+"]"
def edges(g,order):
    inv={v:i for i,v in enumerate(order)}
    return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted((inv[x],inv[y]))) for x,y in g.edges()))+"]"
def fs(s): return "{"+",".join(map(str,sorted(s)))+"}" if s else "∅"
total=0
base_total=0
for k in range(2,14):
    gs=[nx.convert_node_labels_to_integers(g,ordering="sorted") for g in nx.nonisomorphic_trees(k)]
    exprs=[]
    base_exprs=[]
    for g in gs:
        L={v for v in g if g.degree(v)==1}; F=set(g)-L
        col={v:d%2 for v,d in nx.single_source_shortest_path_length(g,0).items()}
        rows=[]
        if len(F)>=3:
            for i in [0,1]:
                A0={v for v in F if col[v]==i}; R0=F-A0
                if not A0 or not R0: continue
                extra={v for v in L if col[v]==i}; B=F|extra; M=A0|extra
                D=len(M)-1
                for A in [F,F-{v for v in A0 if sum(w in F for w in g[v])==1}]:
                    aa=sum(col[v]==i for v in A)
                    if not aa: continue
                    H=g.subgraph(A)
                    assert nx.is_tree(H)
                    order=list(nx.bfs_tree(H,min(A)))
                    assert len(order)==len(A) and A<=B and B-A<=M
                    for x in B-A:
                        p=[v for v in g[x] if v in B]
                        assert len(p)==1 and p[0] in A and col[p[0]]!=i
                    for x in set(g)-B:
                        p=list(g[x])
                        assert len(p)==1 and p[0] in B and (p[0] not in A or col[p[0]]==i)
                    cs=arr("true" if col[v]!=i else "false" for v in order)
                    rows.append("⟨"+",".join([arr(order),edges(H,order),cs,fs(B),fs(M),
                                               str(aa-1),str(len(R0)-1),str(D)])+"⟩")
        base_rows=[]
        for i in [0,1]:
            A={v for v in g if v not in L or col[v]==i}
            high={v for v in A if col[v]==i}
            a=len(high)
            b=len(A)-a
            if not a or not b:
                continue
            H=g.subgraph(A)
            assert nx.is_tree(H)
            order=list(nx.bfs_tree(H,min(A)))
            assert len(order)==len(A)
            for x in set(g)-A:
                par=list(g[x])
                assert len(par)==1 and par[0] in high
            cs=arr("true" if col[v]!=i else "false" for v in order)
            base_rows.append("⟨"+",".join([arr(order),edges(H,order),cs,fs(A),fs(high),
                                             str(a-1),str(b-1),str(a-1)])+"⟩")
        base_total+=len(base_rows)
        base_exprs.append("("+edges(g,list(range(k)))+",["+ ",".join(base_rows)+"])")
        total+=len(rows)
        exprs.append("("+edges(g,list(range(k)))+",["+ ",".join(rows)+"])")
    lines=["import Erdos580.RelativeWitness","namespace Erdos580.GeneratedRelative","open Erdos580.Screening",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    for i in range(0,len(exprs),32):
        j=i//32
        lines += [f"def rows{k}_{j} : Array (Edges × List (RelativeRow {k})) := "+arr(exprs[i:i+32]),
          f"theorem check{k}_{j} : ∀ i : Fin rows{k}_{j}.size, RelativeRowsOK rows{k}_{j}[i.val].1 rows{k}_{j}[i.val].2 := by native_decide",
          f"#print axioms check{k}_{j}",
          f"theorem relaxed_upper{k}_{j} : ∀ i : Fin rows{k}_{j}.size, residual 3 {k} rows{k}_{j}[i.val].1 = residual 0 {k} rows{k}_{j}[i.val].1 := by native_decide",
          f"#print axioms relaxed_upper{k}_{j}"]
    for i in range(0,len(base_exprs),32):
        j=i//32
        lines += [f"def base{k}_{j} : Array (Edges × List (RelativeRow {k})) := "+arr(base_exprs[i:i+32]),
          f"theorem basecheck{k}_{j} : ∀ i : Fin base{k}_{j}.size, BasePeelingRowsOK base{k}_{j}[i.val].1 base{k}_{j}[i.val].2 := by native_decide",
          f"#print axioms basecheck{k}_{j}"]
    lines.append("end Erdos580.GeneratedRelative")
    (out/f"Order{k}.lean").write_text("\n".join(lines)+"\n")
    print(f"Order {k}: {len(gs)} trees, {total} cumulative relative witnesses")
print(f"Generated {total} checked candidate reductions")

print(f"Generated {base_total} elementary peeling witnesses")
