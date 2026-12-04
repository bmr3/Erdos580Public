"""Certify the lower-density branch-three cases at order 13.
The only searched maps are into explicit double-clique templates; no
search over the 13-vertex host graphs is used."""
from pathlib import Path
import networkx as nx
def es(g): return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted(e)) for e in g.edges()))+"]"
def fs(xs): return "{"+",".join(map(str,sorted(xs)))+"}"
def arr(xs): return "#["+",".join(xs)+"]"
def arms_of(g):
    root=next((u for u in g if g.degree(u)==3),None)
    if root is None or sum(g.degree(v)==3 for v in g)!=1 or max(dict(g.degree()).values())!=3:return None
    arms=[]
    for v in sorted(g[root]):
        p=root; arm=[]
        while True:
            arm.append(v)
            nxt=[w for w in g[v] if w!=p]
            if not nxt:break
            p,v=v,nxt[0]
        arms.append(arm)
    return root,sorted(arms,key=lambda a:(len(a),a))
lines=["import GeneratedBlock3.ShortArms13","import Erdos580.ExteriorShortArms","import Erdos580.NearTwoCliques",
       "namespace Erdos580.GeneratedShortArm13","open Erdos580 Erdos580.GraphConnection Erdos580.Screening",
       "set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
count=0
for n,g in enumerate(nx.nonisomorphic_trees(13)):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    t=arms_of(g)
    if t is None:continue
    root,(short,left,right)=t
    lens=sorted(map(len,(short,left,right)))
    if lens not in ([3,3,6],[3,4,5],[2,3,7],[2,4,6]):continue
    proper=(lens[0]==2)
    lowlist=[42,43,44,45] if lens==[2,4,6] else [41,42,43,44,45]
    if proper: short,left=left,short
    A={u for u in g if g.degree(u)>1}
    B=A|set(short)
    B3=A|set(short[:3])
    c=8
    base={root:0}
    base.update({u:i+1 for i,u in enumerate(left[:-1])})
    base.update({u:c-i-1 for i,u in enumerate(right[:-1])})
    assert len(base)<=8 and len(base)==len(set(base.values()))
    a3={u:f"Sum.inl {i}" for u,i in base.items()}
    a4=dict(a3)
    for i,u in enumerate(short):
        a4[u]=f"Sum.inr {i}"
        if i<3:a3[u]=f"Sum.inr {i}"
    for q,mp in [(3,a3),(4,a4)]:
        name=f"ext{q}_{n}"
        lines += [f"def {name} (i : Fin 8) (u : Fin 13) : Sum (Fin 8) (Fin {q}) :=",
                  f"  match ({arr(mp.get(u,'Sum.inl 0') for u in range(13))} : Array (Sum (Fin 8) (Fin {q})))[u.val]?.getD (.inl 0) with",
                  "  | .inl j => .inl (cycleOffset i j)","  | .inr j => .inr j",
                  f"theorem {name}OK : ∀ i : Fin 8, ExteriorTailOK (pattern 13 target{n}) i {fs(B3 if q==3 else B)} "+("{0,2}" if q==3 else "∅")+f" ({name} i) := by native_decide"]
    shape=nx.Graph()
    shape.add_nodes_from(range(13))
    for group in (range(7),range(6,13)):
        shape.add_edges_from((u,v) for u in group for v in group if u<v)
    maps=[]
    for a in range(13):
        for b in range(13):
            H=shape.copy()
            if H.has_edge(a,b):H.remove_edge(a,b)
            gm=nx.algorithms.isomorphism.GraphMatcher(H,g.subgraph(A))
            m=next(gm.subgraph_monomorphisms_iter(),None)
            assert m is not None,(n,a,b)
            inv={v:u for u,v in m.items()}
            maps.append("!["+",".join(str(inv.get(v,0)) for v in range(13))+"]")
    lines += [f"def nearMaps{n} (a b u : Fin 13) : Fin 13 :=",
              f"  (({arr(maps)} : Array (Fin 13 → Fin 13))[a.val*13+b.val]?.getD (fun _ => 0)) u",
              f"theorem nearMaps{n}OK : ∀ a b : Fin 13,",
              f"    (∀ u ∈ ({fs(A)} : Finset (Fin 13)), ∀ v ∈ ({fs(A)} : Finset (Fin 13)), nearMaps{n} a b u=nearMaps{n} a b v → u=v) ∧",
              f"    (∀ u ∈ ({fs(A)} : Finset (Fin 13)), ∀ v ∈ ({fs(A)} : Finset (Fin 13)), (pattern 13 target{n}).Adj u v →",
              f"      (nearTwoClique7 a b).Adj (nearMaps{n} a b u) (nearMaps{n} a b v)) := by native_decide",
              f"theorem leaf{n} : LeafCore (pattern 13 target{n}) {fs(A)} := by unfold LeafCore; native_decide"]
    lines += [f"theorem lowSelected{n} : ∀ (m : Nat), m ∈ ({lowlist} : List Nat) → m ∈ residual 0 13 target{n} := by native_decide"]
    for c in range(9,14):
        if proper and c<13:continue
        lines += [f"theorem lowBudget{n}_{c} : ∀ (m : Nat), m ∈ ({lowlist} : List Nat) → m ∈ eligible{n}_{c} := by native_decide"]
    lines += [f"theorem excluded_low{n} (G : SimpleGraph (Fin 26))",
              "    (hcard : (high G 13).card=13)",
              "    (hdeg : ∀ x ∈ high G 13, (neighbors G x).card=13)",
              "    (hind : ∀ x ∈ (high G 13)ᶜ, ∀ y ∈ (high G 13)ᶜ, ¬ G.Adj x y)",
              f"    (hm : edgeCount (G.induce (high G 13 : Set (Fin 26))) ∈ ({lowlist} : List Nat)) :",
              f"    Contains G (pattern 13 target{n}) := by",
              "  classical",
              "  let L := high G 13",
              "  let H := G.induce (L : Set (Fin 26))",
              "  have hn : Fintype.card (L : Set (Fin 26))=13 := (Fintype.card_coe L).trans hcard",
              "  have hd : ∀ x∈L, 13≤(neighbors G x).card := fun x hx => (mem_high_iff G 13 x).mp hx",
              "  have h41 : 41 ≤ edgeCount H := by",
              f"    have hcheck : ∀ (m : Nat), m ∈ ({lowlist} : List Nat) → (41 ≤ m) := by decide",
              "    exact hcheck _ hm",
              "  by_cases hlong : ∃ (c : Nat) (hc : 0<c) (p : Fin c → (L : Set (Fin 26))), 9 ≤ c ∧ CycleSequence H hc p",
              "  · obtain ⟨c,hc,p,h9,hp⟩ := hlong",
              "    have h13 := Fintype.card_le_of_injective p hp.1.1",
              "    rw [Fintype.card_fin,hn] at h13",
              "    have hs : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 := by omega",
              "    rcases hs with rfl|rfl|rfl|rfl|rfl"]
    for c in range(9,14):
        app=f"proper{n}_{c}" if proper and c<13 else f"global{n}_{c}"
        lines += [f"    · exact {app} G L rfl hcard (fun i => (p i).val)",
                  "        (fun i j h => hp.1.1 (Subtype.ext h)) (fun i => (p i).property)",
                  "        (fun u v h => sequence_pattern_adj H hc p hp u v h)"+(f" hdeg hind (lowBudget{n}_{c} _ hm)" if app.startswith("global") else "")]
    lines += ["  · rcases dense13_cycle8_or_near_cliques H hn h41 with ⟨c,hc,p,h8,hp⟩ | ⟨e,a,b,he⟩",
              "    · have hc8 : c=8 := by",
              "        by_contra h",
              "        exact hlong ⟨c,hc,p,by omega,hp⟩",
              "      subst c",
              "      have hno : ¬ ∃ q : Fin 9 → (L : Set (Fin 26)), CycleSequence H (by decide) q := by",
              "        rintro ⟨q,hq⟩",
              "        exact hlong ⟨9,by decide,q,by decide,hq⟩",
              f"      exact exterior_middle G (pattern 13 target{n}) L hcard hd (by decide) (by decide)",
              f"        (by decide) (by decide) (by decide) p hp hno {fs(B3)} {fs(B)}",
              f"        (fun i => ⟨ext3_{n} i,ext3_{n}OK i⟩) (fun i => ⟨ext4_{n} i,ext4_{n}OK i⟩)",
              f"    · have hok := nearMaps{n}OK a b",
              f"      apply contains_of_induced_core G (pattern 13 target{n}) {fs(A)} L leaf{n}",
              "      · intro v hv",
              "        rw [Fintype.card_fin]",
              "        exact hd v hv",
              f"      · refine ⟨fun u => e (nearMaps{n} a b u.val),?_,?_⟩",
              "        · intro u v h",
              "          exact Subtype.ext (hok.1 u.val u.property v.val v.property (e.injective h))",
              "        · intro u v h",
              "          exact he (hok.2 u.val u.property v.val v.property h)",
              f"#print axioms excluded_low{n}"]
    count+=len(lowlist)
assert count==19
out=Path("GeneratedBlock3")
(out/"LowerBranchThree13.lean").write_text("\n".join(lines+["end Erdos580.GeneratedShortArm13"])+"\n")
print("Nineteen lower-density spider exclusions generated.")
