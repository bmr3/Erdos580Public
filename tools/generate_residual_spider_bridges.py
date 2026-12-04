"""Generate checked bridge embeddings for the seven residual ten-vertex cores.
Python proposes finite layouts and bounds. Lean verifies every layout, the
cyclic neighborhood bound, and the degree-budget implication.
"""
import json
from pathlib import Path
import networkx as nx
from itertools import combinations

def key(g):
    def root(v,p):
        return "("+"".join(sorted(root(w,v) for w in g[v] if w!=p))+")"
    return min(root(v,None) for v in g)
def fs(xs): return "{"+",".join(map(str,sorted(xs)))+"}"
def arr(xs): return "#["+",".join(xs)+"]"
def es(g): return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted(e)) for e in g.edges()))+"]"

def find(g,A,c,d):
    H=nx.cycle_graph(c)
    H.add_edges_from([(c,0),(c,d)])
    P={v for v in A if any(w not in A for w in g[v])}
    F=g.subgraph(A)
    order=list(nx.bfs_tree(F,max(F,key=F.degree)))
    f={}
    used=set()
    def go(i):
        if i==len(order): return dict(f)
        v=order[i]
        parent=next((w for w in F[v] if w in f),None)
        candidates=list(H) if parent is None else list(H[f[parent]])
        for w in candidates:
            if w in used or (w==c and v in P): continue
            f[v]=w
            used.add(w)
            ans=go(i+1)
            if ans is not None: return ans
            del f[v]
            used.remove(w)
        return None
    return go(0)

def alpha(c,D):
    for b in range(c,-1,-1):
        for B in combinations(range(c),b):
            S=set(B)
            if all((i+d)%c not in S for i in B for d in D): return b
    raise AssertionError("empty set missing")

inv=json.loads(Path("../research/block3_residual_inventory.json").read_text())
known={key(nx.Graph(r["edges"])):r for r in inv["rows"] if r["k"]==13 and len(r["core"])==10}
out=Path("GeneratedBlock3")
out.mkdir(exist_ok=True)
counts={c:0 for c in range(9,14)}
seen=set()
for j,g in enumerate(nx.nonisomorphic_trees(13)):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    name=key(g)
    if name not in known: continue
    seen.add(name)
    r=known[name]
    A={v for v in g if g.degree(v)>1}
    assert len(A)==10
    lines=["import Erdos580.ResidualSpiderBridge",
           f"namespace Erdos580.GeneratedSpider{j}",
           "open Erdos580 Erdos580.GraphConnection Erdos580.Screening",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
           f"def target : Edges := {es(g)}",
           f"def core : Finset (Fin 13) := {fs(A)}",
           f"theorem residual_ok : residual 0 13 target = {r['ms']} := by native_decide",
           "#print axioms residual_ok"]
    for c in range(9,14):
        maps={d:find(g,A,c,d) for d in range(1,c)}
        D={d for d,p in maps.items() if p is not None}
        b=alpha(c,D)
        ms=[m for m in r["ms"] if 2*m+13*b<13*c]
        if not ms: continue
        counts[c]+=len(ms)
        suffix=str(c)
        table=[]
        for d in range(c):
            p=maps.get(d)
            table.append(arr("none" if p is None or p.get(u,c)==c else f"some {p[u]}" for u in range(13)))
        lines += [f"def offsets{c} : Finset Nat := {fs(D)}",
                  f"def maps{c} : Array (Array (Option (Fin {c}))) := {arr(table)}",
                  f"def place{c} (i j : Fin {c}) (u : Fin 13) : Option (Fin {c}) :=",
                  f"  ((maps{c}[j.val]?.getD #[])[u.val]?.getD none).map (cycleOffset i)",
                  f"theorem layouts{c} : ∀ i j : Fin {c}, j.val ∈ offsets{c} →",
                  f"    BridgeLayout (pattern 13 target) core i j (place{c} i j) := by",
                  "  native_decide",
                  f"theorem bound{c} : ∀ B : Finset (Fin {c}), AvoidOffsets offsets{c} B → B.card ≤ {b} := by native_decide",
                  f"def eligible{c} : List Nat := {ms}",
                  f"theorem budget{c} : ∀ m ∈ eligible{c}, 2*m+13*{b} < 13*{c} := by native_decide",
                  f"theorem excludes{c} (G : SimpleGraph (Fin 26))",
                  "    (L : Finset (Fin 26)) (hS : Lᶜ.card = 13)",
                  f"    (f : Fin {c} → Fin 26) (hf : Function.Injective f)",
                  "    (hL : ∀ i, f i ∈ L)",
                  f"    (hcycle : ∀ u v, (pattern {c} (cycleEdges {c})).Adj u v → G.Adj (f u) (f v))",
                  "    (hdeg : ∀ x ∈ L, 13 ≤ (neighbors G x).card)",
                  f"    (hm : edgeCount (G.induce (L : Set (Fin 26))) ∈ eligible{c}) :",
                  "    Contains G (pattern 13 target) := by",
                  f"  exact contains_of_bridge_degree_budget G _ L f core offsets{c} {b} hf hL hcycle hdeg hS",
                  f"    (budget{c} _ hm) (fun i j hj => ⟨place{c} i j, layouts{c} i j hj⟩) bound{c}",
                  f"#print axioms excludes{c}"]
    lines.append(f"end Erdos580.GeneratedSpider{j}")
    (out/f"Spider{j}.lean").write_text("\n".join(lines)+"\n")
assert seen==set(known)
assert counts=={9:4,10:42,11:68,12:74,13:74},counts
print("Verified candidate coverage counts by cycle length:",counts)
