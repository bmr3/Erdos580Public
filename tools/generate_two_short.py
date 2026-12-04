from pathlib import Path
import networkx as nx
def fs(xs): return "{"+",".join(map(str,sorted(xs)))+"}"
def arr(xs): return "#["+",".join(xs)+"]"
out=Path("GeneratedBlock3")
for k in (12,13):
    c=k-5
    lines=[f"import GeneratedBlock3.ShortArms{k}","import Erdos580.TwoShortArms","import Erdos580.LastTwelveCycles","import Erdos580.NearTwoCliques",
        f"namespace Erdos580.GeneratedShortArm{k}","open Erdos580 Erdos580.GraphConnection Erdos580.Screening",
        "set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
    count=0
    for n,g in enumerate(nx.nonisomorphic_trees(k)):
        g=nx.convert_node_labels_to_integers(g,ordering="sorted")
        roots=[u for u in g if g.degree(u)==3]
        if len(roots)!=1 or max(dict(g.degree()).values())!=3:continue
        root=roots[0]; arms=[]
        for v in sorted(g[root]):
            p=root; a=[]
            while True:
                a.append(v); nxt=[w for w in g[v] if w!=p]
                if not nxt:break
                p,v=v,nxt[0]
            arms.append(a)
        arms.sort(key=lambda a:(len(a),a))
        a,b,d=arms
        if list(map(len,arms)) != [2,2,c]:continue
        count+=1
        core={u for u in g if g.degree(u)>1}
        selected={12:[36],13:[42,43,44,45]}[k]
        # Use a fixed checked layout for each mode and relative endpoint.
        modes=[]
        for m in range(4):
            js=[]
            for j in range(c):
                mp={root:"Sum.inl 0"}
                A=set(core)
                if m<3:
                    for i,v in enumerate(d[:-1]):mp[v]=f"Sum.inl {i+1}"
                    if m==0:mp[a[0]]="Sum.inr 0";mp[b[0]]="Sum.inr 1"
                    if m==1:mp[a[0]]="Sum.inr 0";mp[b[0]]="Sum.inr 2";mp[b[1]]="Sum.inr 1";A.add(b[1])
                    if m==2:mp[a[0]]="Sum.inr 2";mp[a[1]]="Sum.inr 0";mp[b[0]]="Sum.inr 3";mp[b[1]]="Sum.inr 1";A.update([a[1],b[1]])
                elif j in [1,2,c-2,c-1]:
                    seg=list(range(1,c-1)) if j in [1,c-2] else list(range(2,c))
                    if j==seg[0]:seg.reverse()
                    assert seg[-1]==j
                    free=next(x for x in range(1,c) if x not in seg)
                    for v,h in zip(d[:-2],seg):mp[v]=f"Sum.inl {h}"
                    mp[d[-2]]="Sum.inr 1";mp[a[0]]="Sum.inr 0";mp[b[0]]=f"Sum.inl {free}"
                js.append(arr(mp.get(v,"Sum.inl 0") for v in range(k)))
            modes.append(arr(js))
        lines += [f"def twoMap{n} (i j : Fin {c}) (m : Fin 4) (u : Fin {k}) : TwoSlot {c} :=",
                  f"  let d := (j.val+{c}-i.val)%{c}",
                  f"  let x := ((({arr(modes)} : Array (Array (Array (TwoSlot {c}))))[m.val]?.getD #[])[d]?.getD #[])[u.val]?.getD (.inl 0)",
                  "  match x with | .inl a => .inl (cycleOffset i a) | .inr b => .inr b",
                  f"def twoSet{n} (m : Fin 4) : Finset (Fin {k}) := if m=1 then {fs(core|{b[1]})} else if m=2 then {fs(core|{a[1],b[1]})} else {fs(core)}",
                  f"theorem twoMap{n}OK : ∀ i j : Fin {c}, ∀ m : Fin 4, (m≠3 ∨ j∈twoEnds i) → TwoLayout (pattern {k} target{n}) i j m (twoSet{n} m) (twoMap{n} i j m) := by native_decide",
                  f"theorem twoCycle{n} (G : SimpleGraph (Fin (2*{k}))) (L : Finset (Fin (2*{k}))) (hL : L=high G {k}) (hcard : L.card={k})",
                  f"    (p : Fin {c} → (L : Set (Fin (2*{k})))) (hp : CycleSequence (G.induce (L : Set (Fin (2*{k})))) (by decide) p) : Contains G (pattern {k} target{n}) := by",
                  f"  have hdeg : ∀ x∈L, {k}≤(neighbors G x).card := by intro x hx; rw [hL] at hx; exact (mem_high_iff G {k} x).mp hx",
                  f"  have hS : Lᶜ.card={k} := by rw [Finset.card_compl,Fintype.card_fin,hcard]",
                  f"  exact two_short_cycle_contains G _ L hcard hS (by decide) (by decide) hdeg (fun i => (p i).val)",
                  "    (fun i j h => hp.1.1 (Subtype.ext h)) (fun i => (p i).property)",
                  "    (fun u v h => sequence_pattern_adj _ (by decide) p hp u v h)",
                  f"    (fun i j m h => ⟨twoSet{n} m,twoMap{n} i j m,twoMap{n}OK i j m h⟩)",
                  f"#print axioms twoCycle{n}"]
        if k==13:
            # At density >=42 the verified equality dichotomy is enough.
            shape=nx.Graph();shape.add_nodes_from(range(13))
            for group in (range(7),range(6,13)):
                shape.add_edges_from((u,v) for u in group for v in group if u<v)
            gm=nx.algorithms.isomorphism.GraphMatcher(shape,g.subgraph(core))
            mp=next(gm.subgraph_monomorphisms_iter(),None);assert mp is not None
            inv={v:u for u,v in mp.items()}
            lines += [f"def eqMap{n} : Fin 13 → Fin 13 := !["+",".join(str(inv.get(v,0)) for v in range(k))+"]",
                      f"theorem eqMap{n}OK : (∀ u ∈ ({fs(core)} : Finset (Fin 13)), ∀ v ∈ ({fs(core)} : Finset (Fin 13)), eqMap{n} u=eqMap{n} v → u=v) ∧",
                      f"    (∀ u ∈ ({fs(core)} : Finset (Fin 13)), ∀ v ∈ ({fs(core)} : Finset (Fin 13)), (pattern 13 target{n}).Adj u v → (pattern 13 twoClique7Edges).Adj (eqMap{n} u) (eqMap{n} v)) := by native_decide",
                      f"theorem leafTwo{n} : LeafCore (pattern 13 target{n}) {fs(core)} := by unfold LeafCore; native_decide"]
        lines += [f"theorem excludedTwo{n} (G : SimpleGraph (Fin (2*{k})))",
                  f"    (hcard : (high G {k}).card={k})",
                  f"    (hdeg : ∀ x ∈ high G {k}, (neighbors G x).card={k})",
                  f"    (hind : ∀ x ∈ (high G {k})ᶜ, ∀ y ∈ (high G {k})ᶜ, ¬ G.Adj x y)",
                  f"    (hm : edgeCount (G.induce (high G {k} : Set (Fin (2*{k})))) ∈ ({selected} : List Nat)) : Contains G (pattern {k} target{n}) := by",
                  "  classical",f"  let L := high G {k}",f"  let H := G.induce (L : Set (Fin (2*{k})))",
                  f"  have hn : Fintype.card (L : Set (Fin (2*{k})))={k} := (Fintype.card_coe L).trans hcard"]
        if k==12:
            lines += ["  have hm' : edgeCount H=36 := by simpa using hm",
                      "  rcases cycle12_at36 H hn (by omega) with ⟨c,hc,p,h8,h11,hp⟩ | ⟨p,hp,hno⟩",
                      "  · have hs : c=8 ∨ c=9 ∨ c=10 ∨ c=11 := by omega","    rcases hs with rfl|rfl|rfl|rfl"]
            for d0 in range(8,12):
                lines += [f"    · exact proper{n}_{d0} G L rfl hcard (fun i => (p i).val)",
                          "        (fun i j h => hp.1.1 (Subtype.ext h)) (fun i => (p i).property)",
                          "        (fun u v h => sequence_pattern_adj H hc p hp u v h)"]
            lines += [f"  · exact twoCycle{n} G L rfl hcard p hp"]
        else:
            lines += ["  have hcheck : ∀ (m : Nat), m ∈ ([42,43,44,45] : List Nat) → (42 ≤ m) := by decide",
                      "  have hm42 : 42≤edgeCount H := hcheck _ hm",
                      "  rcases dense13_cycle_or_two_cliques H hn hm42 with ⟨c,hc,p,h8,hp⟩ | ⟨e,he,ha⟩",
                      "  · have h13 := Fintype.card_le_of_injective p hp.1.1",
                      "    rw [Fintype.card_fin,hn] at h13",
                      "    have hs : c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 := by omega",
                      "    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl",
                      f"    · exact twoCycle{n} G L rfl hcard p hp"]
            for d0 in range(9,14):
                app=f"proper{n}_{d0}" if d0<13 else f"global{n}_{d0}"
                lines += [f"    · exact {app} G L rfl hcard (fun i => (p i).val)",
                          "        (fun i j h => hp.1.1 (Subtype.ext h)) (fun i => (p i).property)",
                          "        (fun u v h => sequence_pattern_adj H hc p hp u v h)"+(f" hdeg hind (by\n          have h : ∀ (m : Nat), m ∈ ([42,43,44,45] : List Nat) → m ∈ eligible{n}_{d0} := by native_decide\n          exact h _ hm)" if d0==13 else "")]
            lines += [f"  · apply contains_of_induced_core G (pattern 13 target{n}) {fs(core)} L leafTwo{n}",
                      "    · intro v hv; rw [Fintype.card_fin]; exact (mem_high_iff G 13 v).mp hv",
                      f"    · refine ⟨fun u => e (eqMap{n} u.val),?_,?_⟩",
                      f"      · intro u v h; exact Subtype.ext (eqMap{n}OK.1 u.val u.property v.val v.property (he h))",
                      f"      · intro u v h; exact ha (eqMap{n}OK.2 u.val u.property v.val v.property h)"]
        lines += [f"#print axioms excludedTwo{n}"]
    assert count==1
    (out/f"TwoShort{k}.lean").write_text("\n".join(lines+[f"end Erdos580.GeneratedShortArm{k}"])+"\n")
print("Five concrete two-short-arm exclusions generated.")
