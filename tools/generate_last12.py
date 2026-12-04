from pathlib import Path
import networkx as nx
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
lines=["import GeneratedBlock3.ShortArms12","import Erdos580.LastTwelveCycles",
       "namespace Erdos580.GeneratedShortArm12","open Erdos580 Erdos580.GraphConnection Erdos580.Screening",
       "set_option maxHeartbeats 0"]
count=0
for n,g in enumerate(nx.nonisomorphic_trees(12)):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    t=arms_of(g)
    if t is None:continue
    root,(short,left,right)=t
    lens=list(map(len,(short,left,right)))
    if lens not in ([2,3,6],[2,4,5],[3,4,4]):continue
    proper=lens[0]==2
    if proper:short,left=left,short
    A={u for u in g if g.degree(u)>1}
    B=A|set(short)
    B3=A|set(short[:3])
    c=7
    base={root:0}
    base.update({u:i+1 for i,u in enumerate(left[:-1])})
    base.update({u:c-i-1 for i,u in enumerate(right[:-1])})
    assert len(base)<=7 and len(base)==len(set(base.values()))
    a3={u:f"Sum.inl {i}" for u,i in base.items()}
    a4=dict(a3)
    for i,u in enumerate(short):
        a4[u]=f"Sum.inr {i}"
        if i<3:a3[u]=f"Sum.inr {i}"
    for q,mp in [(3,a3),(4,a4)]:
        name=f"ext{q}_{n}"
        lines += [f"def {name} (i : Fin 7) (u : Fin 12) : Sum (Fin 7) (Fin {q}) :=",
                  f"  match ({arr(mp.get(u,'Sum.inl 0') for u in range(12))} : Array (Sum (Fin 7) (Fin {q})))[u.val]?.getD (.inl 0) with",
                  "  | .inl j => .inl (cycleOffset i j)","  | .inr j => .inr j",
                  f"theorem {name}OK : ∀ i : Fin 7, ExteriorTailOK (pattern 12 target{n}) i {fs(B3 if q==3 else B)} "+("{0,2}" if q==3 else "∅")+f" ({name} i) := by native_decide"]
    lines += [f"theorem residual36_{n} : 36 ∈ residual 0 12 target{n} := by native_decide"]
    if not proper:
        for c in range(8,12):
            lines += [f"theorem lowBudget{n}_{c} : 36 ∈ eligible{n}_{c} := by native_decide"]
    lines += [f"theorem excluded36_{n} (G : SimpleGraph (Fin 24))",
              "    (hcard : (high G 12).card=12)",
              "    (hdeg : ∀ x ∈ high G 12, (neighbors G x).card=12)",
              "    (hind : ∀ x ∈ (high G 12)ᶜ, ∀ y ∈ (high G 12)ᶜ, ¬ G.Adj x y)",
              "    (hm : edgeCount (G.induce (high G 12 : Set (Fin 24))) = 36) :",
              f"    Contains G (pattern 12 target{n}) := by",
              "  classical",
              "  let L := high G 12",
              "  let H := G.induce (L : Set (Fin 24))",
              "  have hn : Fintype.card (L : Set (Fin 24))=12 := (Fintype.card_coe L).trans hcard",
              "  have hd : ∀ x∈L, 12≤(neighbors G x).card := fun x hx => (mem_high_iff G 12 x).mp hx",
              "  have hm' : edgeCount H = 36 := hm",
              "  rcases cycle12_at36 H hn (by omega) with ⟨c,hc,p,h8,h11,hp⟩ | ⟨p,hp,hno⟩",
              "  · have hs : c=8 ∨ c=9 ∨ c=10 ∨ c=11 := by omega",
              "    rcases hs with rfl|rfl|rfl|rfl"]
    for c in range(8,12):
        app=f"proper{n}_{c}" if proper else f"global{n}_{c}"
        lines += [f"    · exact {app} G L rfl hcard (fun i => (p i).val)",
                  "        (fun i j h => hp.1.1 (Subtype.ext h)) (fun i => (p i).property)",
                  "        (fun u v h => sequence_pattern_adj H hc p hp u v h)"+(f" hdeg hind (by rw [hm']; exact lowBudget{n}_{c})" if not proper else "")]
    lines += [f"  · exact exterior_middle G (pattern 12 target{n}) L hcard hd (by decide) (by decide)",
              f"      (by decide) (by decide) (by decide) p hp hno {fs(B3)} {fs(B)}",
              f"      (fun i => ⟨ext3_{n} i,ext3_{n}OK i⟩) (fun i => ⟨ext4_{n} i,ext4_{n}OK i⟩)",
              f"#print axioms excluded36_{n}"]
    count+=1
assert count==3
out=Path("GeneratedBlock3")
(out/"LastTwelve.lean").write_text("\n".join(lines+["end Erdos580.GeneratedShortArm12"])+"\n")
print("Three exact order-12 density-36 exclusions generated.")
