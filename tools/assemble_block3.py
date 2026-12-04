"""Assemble the actual 250 residual exclusions with the original Block 2 list.
All row memberships and all semantic applications are checked in Lean.
Requires the compiled Block 2 and Block 3 modules, not fresh SAT searches.
The Python inventory is only a proposed finite list; Lean checks coverage.
"""
from pathlib import Path
from collections import Counter
import json
import networkx as nx

inventory=json.loads(Path("../research/block3_residual_inventory.json").read_text())
def key(g):
    def root(v,p):
        return "("+"".join(sorted(root(w,v) for w in g[v] if w!=p))+")"
    return min(root(v,None) for v in g)
def lengths(g):
    roots=[u for u in g if g.degree(u)==3]
    if len(roots)!=1 or max(dict(g.degree()).values())!=3:return []
    return sorted(nx.shortest_path_length(g,roots[0],u) for u in g if g.degree(u)==1)
known={(r["k"],key(nx.Graph(r["edges"]))):r for r in inventory["rows"]}
assert len(known)==72
out=Path("GeneratedBlock3")
out.mkdir(exist_ok=True)
counts=Counter()
for k in (11,12,13):
    lines=["import GeneratedBlock2.All","import GeneratedBlock3.ArchivedMaps",
           f"import GeneratedBlock3.ShortArms{k}"]
    if k==12:
        lines+=["import GeneratedBlock3.LastTwelve","import GeneratedBlock3.TwoShort12"]
    if k==13:
        lines+=["import GeneratedBlock3.ArchivedStrictExclusions","import GeneratedBlock3.ArchivedEqualityExclusions",
                "import GeneratedBlock3.PathCoreExclusions","import GeneratedBlock3.ExceptionalExclusions",
                "import GeneratedBlock3.LowerBranchThree13","import GeneratedBlock3.TwoShort13",
                "import GeneratedBlock3.LastSpiderExclusions"]
    lines+=["namespace Erdos580.GeneratedBlock3Assembly",
            "open Erdos580 Erdos580.Screening Erdos580.GraphConnection Erdos580.GeneratedBlock2",
            "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
            f"def RowExcluded{k} (r : Edges × List Nat) : Prop :=",
            f"  ∀ (m : Nat), m ∈ r.2 → ∀ G : SimpleGraph (Fin (2*{k})),",
            f"    (high G {k}).card={k} →",
            f"    (∀ x ∈ high G {k}, (neighbors G x).card={k}) →",
            f"    (∀ x y, x ∉ high G {k} → y ∉ high G {k} → ¬ G.Adj x y) →",
            f"    edgeCount (G.induce (high G {k} : Set (Fin (2*{k}))))=m →",
            f"    Contains G (pattern {k} r.1)"]
    rows=[]
    seen=set()
    for j,g in enumerate(nx.nonisomorphic_trees(k)):
        g=nx.convert_node_labels_to_integers(g,ordering="sorted")
        name=(k,key(g))
        if name not in known:continue
        seen.add(name)
        r=known[name]; ms=r["ms"]; lens=lengths(g)
        ident=f"{k}_{j}"
        target=f"Erdos580.GeneratedBlock3.target_{ident}"
        row=f"row_{ident}"
        rows.append(row)
        lines += [f"def {row} : Edges × List Nat := ({target}, {ms})",
                  f"theorem exclude_{ident} : RowExcluded{k} {row} := by",
                  "  intro m hm G hL hdeg hind he",
                  f"  change m ∈ ({ms} : List Nat) at hm",
                  f"  change Contains G (pattern {k} {target})",
                  f"  have hind' : ∀ x ∈ (high G {k})ᶜ, ∀ y ∈ (high G {k})ᶜ, ¬ G.Adj x y :=",
                  "    fun x hx y hy => hind x y (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)",
                  "  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm",
                  "  rcases hm with "+"|".join(["rfl"]*len(ms))]
        for m in ms:
            ns=f"Erdos580.GeneratedShortArm{k}"
            core="Erdos580.GeneratedBlock3"
            if k==13 and r["cert"] is not None:
                if m==42:
                    group="eq"
                    call=f"{core}.excluded_eq_{ident} G hL he"
                else:
                    group="strict"
                    call=f"{core}.excluded_strict_{ident} G hL (by rw [he]; native_decide)"
            elif lens and lens[0]>=2:
                if lens==[4,4,4]:
                    group="exceptional"
                    call="Erdos580.GeneratedExceptional.excluded_dense G hL (by rw [he]; native_decide)"
                elif m >= {11:32,12:37,13:46}[k]:
                    group="dense"
                    call=f"{ns}.excluded_dense{j} G hL hdeg hind' (by rw [he]; native_decide)"
                elif lens[:2]==[2,2]:
                    group="two"
                    call=f"{ns}.excludedTwo{j} G hL hdeg hind' (by rw [he]; native_decide)"
                elif k==12:
                    group="last12"
                    call=f"{ns}.excluded36_{j} G hL hdeg hind' he"
                elif lens==[2,5,5]:
                    group="last"
                    call=f"{ns}.excludedLast{j} G hL hdeg hind' (by rw [he]; native_decide)"
                else:
                    group="low"
                    call=f"{ns}.excluded_low{j} G hL hdeg hind' (by rw [he]; native_decide)"
            else:
                group="path"
                assert k==13
                call=f"Erdos580.GeneratedPathCore.excluded{j} G hL (by rw [he]; native_decide)"
            lines.append(f"  · exact {call}")
            counts[group]+=1
        lines.append(f"#print axioms exclude_{ident}")
    assert seen=={name for name in known if name[0]==k}
    lines += [f"def assemblyRows{k} : List (Edges × List Nat) := ["+",".join(rows)+"]",
              f"def assemblyPairs{k} : List (Edges × Nat) := assemblyRows{k}.flatMap (fun r => r.2.map (fun m => (r.1,m)))",
              f"theorem exact_coverage{k} : ∀ p ∈ originalResidualPairs {k}, p ∈ assemblyPairs{k} := by native_decide",
              f"theorem all_rows{k} : ∀ r ∈ assemblyRows{k}, RowExcluded{k} r := by",
              "  intro r hr",
              f"  simp only [assemblyRows{k},List.mem_cons,List.not_mem_nil,or_false] at hr",
              "  rcases hr with "+"|".join(["rfl"]*len(rows))]
    lines += [f"  · exact exclude_{row[4:]}" for row in rows]
    lines += [f"theorem original_pairs_excluded{k} (es : Edges) (m : Nat)",
              f"    (hp : (es,m) ∈ originalResidualPairs {k}) (G : SimpleGraph (Fin (2*{k})))",
              f"    (hL : (high G {k}).card={k})",
              f"    (hdeg : ∀ x ∈ high G {k}, (neighbors G x).card={k})",
              f"    (hind : ∀ x y, x ∉ high G {k} → y ∉ high G {k} → ¬ G.Adj x y)",
              f"    (hm : edgeCount (G.induce (high G {k} : Set (Fin (2*{k}))))=m) :",
              f"    Contains G (pattern {k} es) := by",
              f"  obtain ⟨r,hr,hm'⟩ := List.mem_flatMap.mp (exact_coverage{k} _ hp)",
              "  obtain ⟨n,hn,he⟩ := List.mem_map.mp hm'",
              "  have h1 : r.1=es := congrArg Prod.fst he",
              "  have h2 : n=m := congrArg Prod.snd he",
              "  rw [← h1]",
              f"  exact all_rows{k} r hr n hn G hL hdeg hind (hm.trans h2.symm)",
              f"#print axioms exact_coverage{k}",f"#print axioms original_pairs_excluded{k}",
              "end Erdos580.GeneratedBlock3Assembly"]
    (out/f"Assembly{k}.lean").write_text("\n".join(lines)+"\n")
assert counts==Counter({"dense":61,"last12":3,"two":5,"eq":19,"strict":82,"path":46,"exceptional":10,"low":19,"last":5}), counts
lines=["import GeneratedBlock3.Assembly11","import GeneratedBlock3.Assembly12","import GeneratedBlock3.Assembly13",
       "import Erdos580.LeafExtension","import Erdos580.SmallOrders","import Mathlib.Combinatorics.SimpleGraph.Operations",
       "namespace Erdos580.GeneratedBlock3Assembly",
       "open Erdos580 Erdos580.Screening Erdos580.GraphConnection Erdos580.GeneratedBlock2",
       "theorem block3_all_original_pairs_excluded {k : Nat} (hk : k≤13)",
       "    (es : Edges) (m : Nat) (hp : (es,m) ∈ originalResidualPairs k)",
       "    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)",
       "    (hdeg : ∀ x ∈ high G k, (neighbors G x).card=k)",
       "    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)",
       "    (hm : edgeCount (G.induce (high G k : Set (Fin (2*k))))=m) :",
       "    Contains G (pattern k es) := by",
       "  by_cases h10 : k≤10",
       "  · rw [original_residual_empty_through10 k h10] at hp",
       "    simp at hp",
       "  · have h : k=11 ∨ k=12 ∨ k=13 := by omega",
       "    rcases h with rfl|rfl|rfl",
       "    · exact original_pairs_excluded11 es m hp G hL hdeg hind hm",
       "    · exact original_pairs_excluded12 es m hp G hL hdeg hind hm",
       "    · exact original_pairs_excluded13 es m hp G hL hdeg hind hm",
       "#print axioms block3_all_original_pairs_excluded",
       "/-- Semantic closure of Blocks 2 and 3: every actual full-order tree",
       "embeds in every normalized host through order 26. No residual",
       "membership or auxiliary certificate is assumed by the caller. -/",
       "theorem normalized_full_order_contains_through13 {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)",
       "    (G : SimpleGraph (Fin (2*k))) (hL : (high G k).card=k)",
       "    (hdeg : ∀ x ∈ high G k, (neighbors G x).card=k)",
       "    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)",
       "    (T : SimpleGraph (Fin k)) (hT : T.IsTree) : Contains G T := by",
       "  classical",
       "  by_contra hfree",
       "  obtain ⟨es,⟨e⟩,hp⟩ := normalized_original_pair_through13 hk h13 G hL hdeg hind T hT hfree",
       "  exact hfree (contains_of_target_iso G T (pattern k es) e",
       "    (block3_all_original_pairs_excluded h13 es _ hp G hL hdeg hind rfl))",
       "#print axioms normalized_full_order_contains_through13",
       "end Erdos580.GeneratedBlock3Assembly",
       "",
       "namespace Erdos580",
       "open GeneratedBlock3Assembly",
       "set_option maxHeartbeats 0",
       "set_option maxRecDepth 8192",
       "",
       "/-- Add a new leaf at any vertex of a nonempty tree. -/",
       "theorem extend_tree_one {t : Nat} (ht : 1 ≤ t)",
       "    (T : SimpleGraph (Fin t)) (hT : T.IsTree) :",
       "    ∃ R : SimpleGraph (Fin (t+1)), R.IsTree ∧ Contains R T := by",
       "  classical",
       "  let e : Fin t ↪ Fin (t+1) := Fin.castSuccEmb",
       "  let p : Fin t := ⟨0, by omega⟩",
       "  let M : SimpleGraph (Fin (t+1)) := T.map e",
       "  let R : SimpleGraph (Fin (t+1)) := M ⊔ SimpleGraph.edge (e p) (Fin.last t)",
       "  have hlast (i : Fin t) : e i ≠ Fin.last t := by",
       "    intro he",
       "    have hv := congrArg Fin.val he",
       "    change i.val = t at hv",
       "    exact (Nat.ne_of_lt i.isLt) hv",
       "  have hno : ¬ M.Adj (e p) (Fin.last t) := by",
       "    intro ha",
       "    obtain ⟨i,j,hij,hi,hj⟩ := (SimpleGraph.map_adj e T _ _).mp ha",
       "    exact hlast j hj",
       "  have hM : M ≤ R := le_sup_left",
       "  let f : T →g R := ⟨e, by",
       "    intro u v huv",
       "    exact hM ((SimpleGraph.map_adj e T _ _).mpr ⟨u,v,huv,rfl,rfl⟩)⟩",
       "  have hr : R.Connected := by",
       "    apply (SimpleGraph.connected_iff_exists_forall_reachable R).mpr",
       "    refine ⟨e p, ?_⟩",
       "    intro w",
       "    rcases Fin.eq_castSucc_or_eq_last w with ⟨i,rfl⟩ | rfl",
       "    · exact SimpleGraph.Reachable.map f (hT.isConnected.preconnected p i)",
       "    · have ha : (SimpleGraph.edge (e p) (Fin.last t)).Adj (e p) (Fin.last t) :=",
       "        (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩, hlast p⟩",
       "      have hE : SimpleGraph.edge (e p) (Fin.last t) ≤ R := le_sup_right",
       "      exact (show R.Adj (e p) (Fin.last t) from hE ha).reachable",
       "  have hcM : M.edgeFinset.card = T.edgeFinset.card := by",
       "    have h := SimpleGraph.card_edgeFinset_map e T",
       "    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h ⊢",
       "    exact h",
       "  have hcR : R.edgeFinset.card = M.edgeFinset.card + 1 :=",
       "    M.card_edgeFinset_sup_edge hno (hlast p)",
       "  have hcT := hT.card_edgeFinset",
       "  have hc : R.edgeFinset.card + 1 = Fintype.card (Fin (t+1)) := by",
       "    simp only [Fintype.card_fin] at hcT ⊢",
       "    omega",
       "  have hR : R.IsTree := by",
       "    apply SimpleGraph.isTree_iff_connected_and_card.mpr",
       "    refine ⟨hr, ?_⟩",
       "    simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] using hc",
       "  refine ⟨R,hR,e,e.injective,?_⟩",
       "  intro u v huv",
       "  exact f.map_adj huv",
       "",
       "/-- Containment composes without requiring induced embeddings. -/",
       "theorem target_contains_trans {U V W : Type*}",
       "    {G : SimpleGraph U} {R : SimpleGraph V} {T : SimpleGraph W}",
       "    (hGR : Contains G R) (hRT : Contains R T) : Contains G T := by",
       "  obtain ⟨f,hf,ha⟩ := hGR",
       "  obtain ⟨g,hg,hb⟩ := hRT",
       "  refine ⟨f ∘ g,hf.comp hg,?_⟩",
       "  intro u v huv",
       "  exact ha (hb huv)",
       "",
       "/-- Every smaller nonempty tree is contained in a tree of the prescribed order. -/",
       "theorem extend_tree_to {t : Nat} (ht : 1 ≤ t)",
       "    (T : SimpleGraph (Fin t)) (hT : T.IsTree) :",
       "    ∀ k, t ≤ k → ∃ R : SimpleGraph (Fin k), R.IsTree ∧ Contains R T := by",
       "  intro k",
       "  induction k with",
       "  | zero => intro hk; omega",
       "  | succ k ih =>",
       "    intro hk",
       "    by_cases he : t = k+1",
       "    · subst t",
       "      refine ⟨T,hT,id,Function.injective_id,?_⟩",
       "      intro u v huv",
       "      exact huv",
       "    · obtain ⟨Q,hQ,hQT⟩ := ih (by omega)",
       "      obtain ⟨R,hR,hRQ⟩ := extend_tree_one (by omega) Q hQ",
       "      exact ⟨R,hR,target_contains_trans hRQ hQT⟩",
       "",
       "/-- All normalized hosts of even order at most 26 contain every required tree. -/",
       "theorem normalized_even_orders27 : NormalizedEvenOrders27 := by",
       "  intro k hk h13 G hL hdeg hind t ht htk T hT",
       "  by_cases h1 : k = 1",
       "  · subst k",
       "    apply contains_small_tree 2 t G T hT ht (by omega) (by omega)",
       "    simpa using (show 1 ≤ (high G 1).card by omega)",
       "  · obtain ⟨R,hR,hRT⟩ := extend_tree_to ht T hT k htk",
       "    exact target_contains_trans",
       "      (normalized_full_order_contains_through13 (by omega) h13 G hL hdeg hind R hR) hRT",
       "",
       "/-- The vertex formulation of Erdős problem 580 for all 1 ≤ n ≤ 27. -/",
       "theorem target27 : Target27 := target27_of_normalized normalized_even_orders27",
       "",
       "#print axioms extend_tree_one",
       "#print axioms extend_tree_to",
       "#print axioms normalized_even_orders27",
       "#print axioms target27",
       "end Erdos580"]
(out/"AssemblyAll.lean").write_text("\n".join(lines)+"\n")
print("Proposed exact 250-pair assembly; Lean must verify coverage and every application.",dict(counts))
