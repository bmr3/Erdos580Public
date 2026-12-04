"""Certify the residual arithmetic and archived core maps on the exact labels
used by the existing tree-cover generator. Python proposes maps; Lean checks them.
No claim of exclusion is made without the long-cycle hypothesis and certificate.
"""
import json
from pathlib import Path
import sys
import networkx as nx
sys.path.insert(0, str(Path.cwd()))
from regenerate_bundle import CORES

inventory = json.loads(Path("../research/block3_residual_inventory.json").read_text())
def key(g):
    def root(v,p):
        return "("+"".join(sorted(root(w,v) for w in g[v] if w!=p))+")"
    return min(root(v,None) for v in g)
def edge_expr(g):
    return "["+",".join(f"({a},{b})" for a,b in sorted(tuple(sorted(e)) for e in g.edges()))+"]"
def arr(xs): return "#["+",".join(map(str,xs))+"]"
def ls(xs): return "["+",".join(map(str,xs))+"]"
def fs(xs): return "{"+",".join(map(str,sorted(xs)))+"}"

known={}
for r in inventory["rows"]:
    g=nx.Graph(r["edges"])
    assert len(g)==r["k"] and nx.is_tree(g)
    name=(r["k"],key(g))
    assert name not in known
    known[name]=r

cores=[]
for m,edges in CORES:
    g=nx.Graph(edges)
    relabel={v:i for i,v in enumerate(sorted(g))}
    # Exactly the list emitted by emit_graph_witness.py, not merely an isomorphic list.
    exact_edges=[(relabel[u],relabel[v]) for u,v in g.edges]
    g=nx.relabel_nodes(g,relabel)
    cores.append((m,g,exact_edges))

lines=["import Erdos580.ResidualCoreBridge",
       "namespace Erdos580.GeneratedBlock3",
       "open Erdos580 Erdos580.Screening Erdos580.GraphConnection",
       "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
shape=nx.Graph()
shape.add_nodes_from(range(13))
for group in (range(7),range(6,13)):
    shape.add_edges_from((u,v) for u in group for v in group if u<v)
assert shape.number_of_edges()==42
applications=["import GeneratedBlock3.ArchivedMaps","import Generated.CoreTheorems","namespace Erdos580.GeneratedBlock3","open Erdos580 Erdos580.Screening Erdos580.GraphConnection"]
seen=set()
strict=["import GeneratedBlock3.ArchivedApplications","import Erdos580.CoreCircumference","namespace Erdos580.GeneratedBlock3","open Erdos580 Erdos580.Screening Erdos580.GraphConnection","set_option maxHeartbeats 0"]
equality=["import GeneratedBlock3.ArchivedApplications","import Erdos580.CoreCircumference","import Erdos580.CircumferenceEquality","namespace Erdos580.GeneratedBlock3","open Erdos580 Erdos580.Screening Erdos580.GraphConnection","set_option maxHeartbeats 0"]
strict_count=0
equality_pairs=0
covered=0
targets=0
for k in range(11,14):
    for j,g in enumerate(nx.nonisomorphic_trees(k)):
        g=nx.convert_node_labels_to_integers(g,ordering="sorted")
        name=(k,key(g))
        if name not in known: continue
        seen.add(name)
        r=known[name]
        ident=f"{k}_{j}"
        es=f"target_{ident}"
        ms=f"ms_{ident}"
        lines += [f"def {es} : Edges := {edge_expr(g)}",
                  f"def {ms} : List Nat := {ls(r['ms'])}",
                  f"theorem residual_{ident} : residual 0 {k} {es} = {ms} := by native_decide",
                  f"#print axioms residual_{ident}"]
        if k!=13 or r["cert"] is None: continue
        ci=r["cert"]
        m,F,exact_edges=cores[ci-1]
        assert m==r["threshold"]
        A=sorted(v for v in g if g.degree(v)>1)
        H=g.subgraph(A)
        match=nx.algorithms.isomorphism.GraphMatcher(H,F)
        assert match.is_isomorphic()
        mp=match.mapping
        images=[mp.get(v,0) for v in range(k)]
        c=f"core_{ident}"
        row=f"map_{ident}"
        ok=f"map_ok_{ident}"
        lines += [f"def {c} : Edges := "+("["+",".join(f"({a},{b})" for a,b in exact_edges)+"]"),
                  f"def {row} : ArchivedCoreRow := ⟨{fs(A)},{arr(images)}⟩",
                  f"theorem {ok} : ArchivedCoreOK {es} {c} {row} := by native_decide",
                  f"theorem threshold_{ident} : ∀ x ∈ {ms}, {m} ≤ x := by native_decide",
                  f"theorem conditional_{ident} (G : SimpleGraph (Fin 26))",
                  "    (hL : (high G 13).card = 13)",
                  f"    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) ∈ residual 0 13 {es})",
                  "    (hc : ∃ c : Nat, 8 ≤ c ∧ Contains (G.induce (high G 13 : Set (Fin 26))) (pattern c (cycleEdges c)))",
                  f"    (cert : ∀ H : SimpleGraph (Fin 13), {m} ≤ edgeCount H →",
                  f"      (∃ c : Nat, 8 ≤ c ∧ CycleAt H c) → Contains H (pattern 9 {c})) :",
                  f"    Contains G (pattern 13 {es}) := by",
                  f"  rw [residual_{ident}] at hm",
                  f"  exact archivedCoreOK_sound {es} {c} {row} {ok} G hL {m} (threshold_{ident} _ hm) hc cert",
                  f"#print axioms {ok}",f"#print axioms conditional_{ident}"]
        if 42 in r["ms"]:
            matcher=nx.algorithms.isomorphism.GraphMatcher(shape,F)
            match_shape=next(matcher.subgraph_monomorphisms_iter())
            inv={v:u for u,v in match_shape.items()}
            assert len(inv)==9
            image=f"eq_image_{ident}"
            inc=f"eq_injective_{ident}"
            adj=f"eq_adj_{ident}"
            lines += [f"def {image} (u : Fin 9) : Fin 13 := ({arr(inv[u] for u in range(9))} : Array (Fin 13))[u.val]?.getD 0",
                      f"theorem {inc} : Function.Injective {image} := by native_decide",
                      f"theorem {adj} : ∀ u v : Fin 9, (pattern 9 {c}).Adj u v →",
                      f"    (pattern 13 twoClique7Edges).Adj ({image} u) ({image} v) := by",
                      "  native_decide",
                      f"theorem equality_shape_{ident} (G : SimpleGraph (Fin 26))",
                      "    (hshape : Contains (G.induce (high G 13 : Set (Fin 26))) (pattern 13 twoClique7Edges)) :",
                      f"    Contains G (pattern 13 {es}) := by",
                      f"  exact archivedCoreOK_of_twoClique7 {es} {c} {row} {ok} G hshape",
                      f"    ⟨{image},{inc},fun {{u v}} h => {adj} u v h⟩",
                      f"#print axioms equality_shape_{ident}"]
            equality += [f"theorem eq_residual_{ident} : 42 ∈ residual 0 13 {es} := by native_decide",
                         f"theorem excluded_eq_{ident} (G : SimpleGraph (Fin 26))",
                         "    (hL : (high G 13).card=13)",
                         "    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) = 42) :",
                         f"    Contains G (pattern 13 {es}) := by",
                         "  let H := G.induce (high G 13 : Set (Fin 26))",
                         "  have hn : Fintype.card (high G 13 : Set (Fin 26)) = 13 := (Fintype.card_coe (high G 13)).trans hL",
                         "  rcases dense13_cycle_or_two_cliques H hn (le_of_eq (show edgeCount H = 42 from hm).symm) with ⟨c,hc,p,h8,hp⟩ | hs",
                         f"  · exact applied_{ident} G hL (by rw [hm]; exact eq_residual_{ident}) ⟨c,h8,contains_cycle_of_sequence H hc p hp⟩",
                         f"  · exact equality_shape_{ident} G hs",
                         f"#print axioms excluded_eq_{ident}"]
            equality_pairs+=1
        applications += [f"theorem applied_{ident} (G : SimpleGraph (Fin 26))",
                         "    (hL : (high G 13).card = 13)",
                         f"    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) ∈ residual 0 13 {es})",
                         "    (hc : ∃ c : Nat, 8 ≤ c ∧ Contains (G.induce (high G 13 : Set (Fin 26))) (pattern c (cycleEdges c))) :",
                         f"    Contains G (pattern 13 {es}) := by",
                         f"  exact conditional_{ident} G hL hm hc core_{ci}_of_long_cycle",
                         f"#print axioms applied_{ident}"]
        eligible=[x for x in r["ms"] if x>42]
        if eligible:
            strict_count+=len(eligible)
            strict += [f"def strict_ms_{ident} : List Nat := {ls(eligible)}",
                       f"theorem strict_ok_{ident} : ∀ m ∈ strict_ms_{ident}, m ∈ residual 0 13 {es} ∧ 42 < m := by native_decide",
                       f"theorem excluded_strict_{ident} (G : SimpleGraph (Fin 26))",
                       "    (hL : (high G 13).card=13)",
                       f"    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) ∈ strict_ms_{ident}) :",
                       f"    Contains G (pattern 13 {es}) := by",
                       f"  have hh := strict_ok_{ident} _ hm",
                       f"  exact applied_{ident} G hL hh.1 (high13_long_cycle_of_strict_density G hL hh.2)",
                       f"#print axioms excluded_strict_{ident}"]
        assert all(x>=m for x in r["ms"])
        covered+=len(r["ms"])
        targets+=1
assert seen==set(known)
assert len(seen)==72 and sum(len(r["ms"]) for r in known.values())==250
assert covered==101 and equality_pairs==19
lines+=["end Erdos580.GeneratedBlock3"]
out=Path("GeneratedBlock3")
out.mkdir(exist_ok=True)
(out/"ArchivedMaps.lean").write_text("\n".join(lines)+"\n")
(out/"ArchivedApplications.lean").write_text("\n".join(applications+["end Erdos580.GeneratedBlock3"])+"\n")
(out/"ArchivedEqualityExclusions.lean").write_text("\n".join(equality+["end Erdos580.GeneratedBlock3"])+"\n")
assert strict_count==82
(out/"ArchivedStrictExclusions.lean").write_text("\n".join(strict+["end Erdos580.GeneratedBlock3"])+"\n")
print(f"Strict-density exclusions prepared: {strict_count} pairs.")
print(f"Proposed {len(seen)} residual target rows, {targets} archived maps, {covered} conditional pairs.")
