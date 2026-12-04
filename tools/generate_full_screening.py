"""Produce checked cores and verify complete arithmetic screening without shape shortcuts.
All rows are verified in Lean. NetworkX only supplies candidate layouts."""
from pathlib import Path
import networkx as nx
out=Path("GeneratedFullScreen")
out.mkdir(exist_ok=True)
def arr(xs): return "#["+",".join(map(str,xs))+"]"
def edges(g,order):
    inv={v:i for i,v in enumerate(order)}
    return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted((inv[x],inv[y]))) for x,y in g.edges()))+"]"
expected={10:5,11:15,12:73,13:313}
for k in range(2,14):
    rows=[]
    for g in nx.nonisomorphic_trees(k):
        g=nx.convert_node_labels_to_integers(g,ordering="sorted")
        es=edges(g,list(range(k)))
        if max(dict(g.degree()).values())==k-1:
            rows.append("("+es+",none)")
            continue
        L={v for v in g if g.degree(v)==1}
        F=g.subgraph(set(g)-L)
        assert len(F)>=2 and nx.is_tree(F)
        order=list(nx.bfs_tree(F,min(F)))
        parent=[next(iter(g[x])) if x in L else x for x in range(k)]
        lam=max(sum(w in L for w in g[v]) for v in F)
        allow=max(dict(F.degree()).values())==len(F)-1
        row="⟨"+",".join([arr(order),edges(F,order),arr(parent),str(lam),
                         "true" if allow else "false"])+"⟩"
        rows.append("("+es+",some "+row+")")
    lines=["import AssembledScreening","namespace Erdos580.GeneratedFullScreen",
           "open Erdos580.Screening","set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    names=[]
    for i in range(0,len(rows),32):
        n=i//32
        name=f"rows{k}_{n}"
        names.append(name)
        lines += [f"def {name} : Array (Edges × Option (CoreRow {k})) := "+arr(rows[i:i+32]),
          f"theorem check{k}_{n} : ∀ i : Fin {name}.size, FinalRowOK {name}[i.val].1 {name}[i.val].2 := by native_decide",
          f"#print axioms check{k}_{n}"]
    lines += [f"def rows{k} := "+" ++ ".join(names),
       f"theorem total{k} : (rows{k}.foldl (fun s r => s+(finalRowCases r.1 r.2).length) 0) = {expected.get(k,0)} := by native_decide",
       f"#print axioms total{k}","end Erdos580.GeneratedFullScreen"]
    (out/f"Order{k}.lean").write_text("\n".join(lines)+"\n")
    print(f"Order {k}: {len(rows)} core candidates")
