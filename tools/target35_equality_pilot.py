"""Untrusted finite equality-layout producer; Lean checks every row."""
import networkx as nx
from itertools import islice
from pathlib import Path
out=Path("GeneratedEquality35Pilot")
out.mkdir(exist_ok=True)
def arr(xs):
    return "#["+",".join(map(str,xs))+"]"
def edge_expr(g, order):
    inv={v:i for i,v in enumerate(order)}
    return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted((inv[x],inv[y]))) for x,y in g.edges()))+"]"
def bfs_order(g, prefix, excluded=()):
    seen=set(prefix)|set(excluded)
    order=list(prefix)
    for v in order:
        for u in sorted(g[v]):
            if u not in seen:
                order.append(u)
                seen.add(u)
    assert len(order)==len(g)-len(excluded)
    return order
for n in (14,17):
    gs=[nx.convert_node_labels_to_integers(g,ordering="sorted") for g in islice(nx.nonisomorphic_trees(n),3)] + [nx.star_graph(n-1)]
    es=[]; rows=[]
    for g in gs:
        es.append(edge_expr(g,list(range(n))))
        star=next((v for v in g if g.degree(v)==n-1),None)
        if star is not None:
            rows.append(f".star {star}")
            continue
        # A terminal branch vertex has one non-leaf neighbor.
        p=next(v for v in g if g.degree(v)>=2 and sum(g.degree(w)>1 for w in g[v])==1)
        leaves=sorted(w for w in g[p] if g.degree(w)==1)
        root=next(w for w in g[p] if g.degree(w)>1)
        core=g.copy()
        core.remove_nodes_from([p]+leaves)
        a=len(core); s=len(leaves)
        assert a>=2 and s>=1 and nx.is_tree(core)
        order=bfs_order(core,[root])
        row=order+[p]+leaves
        # Reserve a leaf at one endpoint of a path of length 2.
        start,mid,end,last=next((v,w,z,l) for v in g for l in g[v] if g.degree(l)==1
          for w in g[v] if w!=l for z in g[w] if z!=v and z!=l)
        seed=bfs_order(g,[start,mid,end],[last])+[last]
        assert all(sum(g.has_edge(v,w) for w in seed[:i])==1 for i,v in enumerate(seed) if i>=3)
        rows.append(f".branch {a} {s} 0 {edge_expr(core,order)} {arr(row)} {edge_expr(g,seed)} {arr(seed)}")
    lines=["import Erdos580.EqualityLayoutCheck","namespace Erdos580.GeneratedEquality35Pilot","open Erdos580.Equality",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    chunks=[]
    for i in range(0,len(gs),64):
        j=i//64
        lines += [f"def es{n}_{j} : Array Edges := "+arr(es[i:i+64]),
                  f"def rs{n}_{j} : Array (EqualityLayout {n}) := "+arr(rows[i:i+64])]
        chunks.append(j)
    lines += [f"def es{n} : Array Edges := "+" ++ ".join(f"es{n}_{j}" for j in chunks),
              f"def rs{n} : Array (EqualityLayout {n}) := "+" ++ ".join(f"rs{n}_{j}" for j in chunks),
              f"theorem equality_layouts{n} : LayoutTableOK (by decide : 0<{n}) es{n} rs{n} := by decide +kernel",
              f"#print axioms equality_layouts{n}","end Erdos580.GeneratedEquality35Pilot"]
    (out/f"Order{n}.lean").write_text("\n".join(lines)+"\n")
    print(f"Order {n}: {len(gs)} actual equality layout candidates (pilot only)")
