"""Construct short-arm spider layouts directly from their arm lengths.
No enumeration of host graphs; the only enumeration is the existing
canonical tree list, to retain its exact target labels.
"""
from pathlib import Path
import json
import networkx as nx

known=json.loads('{"11:3,3,4":[32],"11:2,3,5":[32],"12:3,4,4":[36,37,38,39,40,41],"12:3,3,5":[39,40,41],"12:2,4,5":[36,37,38,39,40,41],"12:2,3,6":[36,37,38,39,40,41],"12:2,2,7":[36,37,38,39,40,41],"13:3,4,5":[41,42,43,44,45,46,47,48,49,50,51],"13:3,3,6":[41,42,43,44,45,46,47,48,49,50,51],"13:2,5,5":[41,42,43,44,45,46,47,48,49,50,51],"13:2,4,6":[42,43,44,45,46,47,48,49,50,51],"13:2,3,7":[41,42,43,44,45,46,47,48,49,50,51],"13:2,2,8":[42,43,44,45,46,47,48,49,50,51]}')
def fs(xs): return "{"+",".join(map(str,sorted(xs)))+"}"
def arr(xs): return "#["+",".join(xs)+"]"
def es(g): return "["+",".join(f"({u},{v})" for u,v in sorted(tuple(sorted(e)) for e in g.edges()))+"]"
def arms_of(g):
    centers=[x for x in g if g.degree(x)==3]
    if len(centers)!=1 or max(dict(g.degree()).values())>3: return None
    root=centers[0]
    arms=[]
    for x in sorted(g[root]):
        arm=[]
        parent=root
        while True:
            arm.append(x)
            following=[w for w in g[x] if w!=parent]
            if not following: break
            parent,x=x,following[0]
        arms.append(arm)
    return root,sorted(arms,key=lambda a:(len(a),a))

out=Path("GeneratedBlock3")
out.mkdir(exist_ok=True)
seen=set()
counts={}
closed=0
for k in (11,12,13):
    lines=["import Erdos580.SpiderCycleSelection",f"namespace Erdos580.GeneratedShortArm{k}",
           "open Erdos580 Erdos580.GraphConnection Erdos580.Screening",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    for n,g in enumerate(nx.nonisomorphic_trees(k)):
        g=nx.convert_node_labels_to_integers(g,ordering="sorted")
        t=arms_of(g)
        if t is None: continue
        root,(short,left,right)=t
        key=f"{k}:"+",".join(str(len(a)) for a in (short,left,right))
        if key not in known: continue
        assert key not in seen
        seen.add(key)
        ms=known[key]
        a,b,d=map(len,(short,left,right))
        core={v for v in g if g.degree(v)>1}
        # On the direct tail, every omitted leaf still has a high parent.
        # The two-edge tail includes both first short-arm vertices; for
        # a=2 the second is the original leaf, so the low vertex has no
        # remaining leaf to restore.
        via=core|set(short[:2])
        target=f"target{n}"
        ad=f"core{n}"
        av=f"via{n}"
        lines += [f"def {target} : Edges := {es(g)}",
                  f"theorem residual{n} : residual 0 {k} {target} = {ms} := by native_decide",
                  f"def {ad} : Finset (Fin {k}) := {fs(core)}",
                  f"def {av} : Finset (Fin {k}) := {fs(via)}"]
        for c in range(k-4,k+1):
            if c<b+d-1: continue
            z=f"{n}_{c}"
            base={root:0}
            base.update({x:i+1 for i,x in enumerate(left[:-1])})
            base.update({x:(c-i-1)%c for i,x in enumerate(right[:-1])})
            assert len(base)==len(set(base.values()))
            def tail_array(direct):
                m={v:f"some (some {w})" for v,w in base.items()}
                m[short[0]]="some none" if direct else "none"
                if not direct: m[short[1]]="some none"
                return arr(m.get(v,"none") for v in range(k))
            lines += [f"def tail{z} (i : Fin {c}) (u : Fin {k}) : ShortTailVertex {c} :=",
                      f"  (({tail_array(False)} : Array (ShortTailVertex {c}))[u.val]?.getD none).map (Option.map (cycleOffset i))",
                      f"theorem tailOK{z} : ∀ i : Fin {c}, ShortTailLayout (pattern {k} {target}) {av} false i (tail{z} i) := by native_decide"]
            # Common host-side conditions for every application.
            hdr=[f"    (G : SimpleGraph (Fin (2*{k}))) (L : Finset (Fin (2*{k})))",
                 f"    (hL : L = high G {k}) (hcard : L.card = {k})",
                 f"    (f : Fin {c} → Fin (2*{k})) (hf : Function.Injective f) (hfin : ∀ i, f i ∈ L)",
                 f"    (hcycle : ∀ u v, (pattern {c} (cycleEdges {c})).Adj u v → G.Adj (f u) (f v))"]
            if a==2 and c<k:
                lines += [f"def direct{z} (i : Fin {c}) (u : Fin {k}) : ShortTailVertex {c} :=",
                          f"  (({tail_array(True)} : Array (ShortTailVertex {c}))[u.val]?.getD none).map (Option.map (cycleOffset i))",
                          f"theorem directOK{z} : ∀ i : Fin {c}, ShortTailLayout (pattern {k} {target}) {ad} true i (direct{z} i) := by native_decide",
                          f"theorem proper{z}"]+hdr+[
                          f"    : Contains G (pattern {k} {target}) := by",
                          f"  exact contains_of_proper_cycle_tail_layout G _ L {ad} {av} hL hcard (by decide) (by decide) f hf hfin hcycle",
                          f"    (fun i => ⟨direct{z} i,directOK{z} i⟩) (fun i => ⟨tail{z} i,tailOK{z} i⟩)",
                          f"#print axioms proper{z}"]
                counts[f"{k}:{c}"]=counts.get(f"{k}:{c}",0)+len(ms)
                continue
            # The unused position b follows the first reserved arm.
            # It lies outside the second reserved arm iff b+d <= c.
            if b+d>c: continue
            elig=[m for m in ms if 2*m+k*max(c//2,k-c)<k*k]
            if not elig: continue
            bm={v:f"some {w}" for v,w in base.items()}
            bm[short[0]]="none"
            bm[short[1]]=f"some {b}"
            lines += [f"def bridge{z} (i : Fin {c}) (u : Fin {k}) : Option (Fin {c}) :=",
                      f"  (({arr(bm.get(v,'none') for v in range(k))} : Array (Option (Fin {c})))[u.val]?.getD none).map (cycleOffset i)",
                      f"theorem bridgeOK{z} : ∀ i : Fin {c}, ShortBridgeLayout (pattern {k} {target}) {av} i {b} (bridge{z} i) := by native_decide",
                      f"def eligible{z} : List Nat := {elig}",
                      f"theorem budget{z} : ∀ m ∈ eligible{z}, 2*m+{k}*max ({c}/2) ({k}-{c}) < {k}*{k} := by native_decide",
                      f"theorem global{z}"]+hdr+[
                      f"    (hdeg : ∀ x ∈ L, (neighbors G x).card = {k})",
                      "    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)",
                      f"    (hm : edgeCount (G.induce (L : Set (Fin (2*{k})))) ∈ eligible{z}) :",
                      f"    Contains G (pattern {k} {target}) := by",
                      f"  exact contains_of_short_arm_global_budget G _ L {av} {av} hL hcard f hf hfin hcycle hdeg hind {b}",
                      f"    (fun i => ⟨bridge{z} i,bridgeOK{z} i⟩) (fun i => ⟨tail{z} i,tailOK{z} i⟩) (budget{z} _ hm)",
                      f"#print axioms global{z}"]
            counts[f"{k}:{c}"]=counts.get(f"{k}:{c}",0)+len(elig)
        threshold={11:32,12:37,13:46}[k]
        selected=[m for m in ms if m>=threshold]
        assert selected
        closed+=len(selected)
        cycles=list(range(k-4,12))
        assert cycles
        lines += [f"def selected{n} : List Nat := {selected}",
                  f"theorem selectedDensity{n} : ∀ (m : Nat), m ∈ selected{n} → ({threshold} ≤ m) ∧ (m ∈ residual 0 {k} {target}) := by native_decide"]
        for c in cycles:
            if a==2 and c<k: continue
            z=f"{n}_{c}"
            lines += [f"theorem selectedBudget{z} : ∀ m ∈ selected{n}, m ∈ eligible{z} := by native_decide"]
        lines += [f"theorem excluded_dense{n} (G : SimpleGraph (Fin (2*{k})))",
                  f"    (hcard : (high G {k}).card={k})",
                  f"    (hdeg : ∀ x ∈ high G {k}, (neighbors G x).card={k})",
                  f"    (hind : ∀ x ∈ (high G {k})ᶜ, ∀ y ∈ (high G {k})ᶜ, ¬ G.Adj x y)",
                  f"    (hm : edgeCount (G.induce (high G {k} : Set (Fin (2*{k})))) ∈ selected{n}) :",
                  f"    Contains G (pattern {k} {target}) := by",
                  f"  let L := high G {k}",
                  f"  let H := G.induce (L : Set (Fin (2*{k})))",
                  f"  have hn : Fintype.card (L : Set (Fin (2*{k})))={k} := (Fintype.card_coe L).trans hcard",
                  f"  obtain ⟨c,hc,p,hlo,hhi,hp⟩ := selected_spider_cycle{k} H hn (selectedDensity{n} _ hm).1",
                  "  have hc' : "+" ∨ ".join(f"c={c}" for c in cycles)+" := by omega",
                  "  rcases hc' with "+" | ".join("rfl" for c in cycles)]
        for c in cycles:
            z=f"{n}_{c}"
            app=f"proper{z}" if a==2 and c<k else f"global{z}"
            lines += [f"  · exact {app} G L rfl hcard (fun i => (p i).val)",
                      "      (fun i j h => hp.1.1 (Subtype.ext h)) (fun i => (p i).property)",
                      "      (fun u v h => sequence_pattern_adj H hc p hp u v h)"]
            if app.startswith("global"):
                lines[-1]+=f" hdeg hind (selectedBudget{z} _ hm)"
        lines += [f"#print axioms excluded_dense{n}"]
    (out/f"ShortArms{k}.lean").write_text("\n".join(lines+[f"end Erdos580.GeneratedShortArm{k}"])+"\n")
assert seen==set(known) and len(seen)==13
assert sum(map(len,known.values()))==93
assert closed==61
print(f"Unconditional dense short-arm exclusions: {closed} pairs.")
print("Short-arm conditional coverage by order and cycle length:",counts)
