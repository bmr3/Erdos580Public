"""Untrusted witness generator. Lean checks all rows, not NetworkX claims."""
import networkx as nx
from pathlib import Path

def signature(g):
    def rooted(v, parent):
        return "(" + "".join(sorted(rooted(w,v) for w in g[v] if w != parent)) + ")"
    return min(rooted(v, None) for v in g)

def trees(n):
    if n == 1:
        return [nx.empty_graph(1)]
    return [nx.convert_node_labels_to_integers(g, ordering="sorted")
            for g in nx.nonisomorphic_trees(n)]

def arr(xs):
    return "#[" + ",".join(xs) + "]"

def edges(g):
    return "[" + ",".join(f"({u},{v})" for u,v in sorted(tuple(sorted(e)) for e in g.edges())) + "]"

out = Path("GeneratedTrees")
out.mkdir(exist_ok=True)
levels = {n: trees(n) for n in range(1,14)}
for n, gs in levels.items():
    chunks = [gs[i:i+128] for i in range(0,len(gs),128)]
    defs = "\n".join(f"def level{n}_{i} : TreeLevel := " + arr(map(edges, chunk))
                     for i,chunk in enumerate(chunks))
    concat = " ++ ".join(f"level{n}_{i}" for i in range(len(chunks)))
    (out / f"Level{n}.lean").write_text(
        "import Erdos580.TreeWitness\nnamespace Erdos580.GeneratedTrees\n"
        + "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        + defs + "\n" + f"{'def' if n == 1 else 'opaque'} level{n} : TreeLevel := " + concat
        + "\nend Erdos580.GeneratedTrees\n")
total = 0
for n in range(1,13):
    xs, ys = levels[n], levels[n+1]
    index = {signature(g): j for j,g in enumerate(ys)}
    rows = []
    for g in xs:
        for p in range(n):
            h = g.copy()
            h.add_edge(p,n)
            j = index[signature(h)]
            mapping = dict(nx.algorithms.isomorphism.tree_isomorphism(h, ys[j]))
            assert set(mapping) == set(range(n+1))
            assert len(set(mapping.values())) == n+1
            assert {tuple(sorted((mapping[u],mapping[v]))) for u,v in h.edges()} == {
                tuple(sorted(e)) for e in ys[j].edges()}
            rows.append(f"({j},"+arr(str(mapping[i]) for i in range(n+1))+")")
    total += len(rows)
    # Split the array literals to avoid a very large single syntax node.
    chunks = [arr(rows[i:i+256]) for i in range(0,len(rows),256)]
    defs = "\n".join(f"def rows{n}_{i} : AttachmentRows := {s}" for i,s in enumerate(chunks))
    concat = " ++ ".join(f"rows{n}_{i}" for i in range(len(chunks)))
    (out / f"Closure{n}.lean").write_text(
        f"import GeneratedTrees.Level{n}\nimport GeneratedTrees.Level{n+1}\n"
        "namespace Erdos580.GeneratedTrees\nset_option maxRecDepth 100000\n"
        "set_option maxHeartbeats 0\n" + defs + "\n"
        + f"opaque rows{n} : AttachmentRows := {concat}\n"
        + f"theorem closure{n} : levelClosureOK {n} level{n} level{n+1} rows{n} := by native_decide\n"
        + f"#print axioms closure{n}\nend Erdos580.GeneratedTrees\n")
    print(f"order {n}->{n+1}: {len(xs)} representatives, {len(rows)} checked candidate rows")
print(f"Generated {total} attachment witnesses")
imports = "\n".join(f"import GeneratedTrees.Closure{n}" for n in range(1,13))
cases = "\n".join(f"  | {n} => levelGraphs {n} level{n}" for n in range(1,14))
# Prove the closed membership cases without unfolding the large tables.
# Explicit equation lemmas keep the elaborator away from the array literals.
equations = "\n".join(f"theorem reps_eq{n} : representatives {n} = levelGraphs {n} level{n} := rfl" for n in range(1,14))
branches = "\n".join(f"    · rw [reps_eq{n}, reps_eq{n+1}]\n      exact levelClosure_sound {n} level{n} level{n+1} rows{n} closure{n}" for n in range(1,13))
disjunction = " ∨ ".join(f"n = {n}" for n in range(1,13))
pattern = " | ".join(["rfl"]*12)
(out / "All.lean").write_text(imports + "\nnamespace Erdos580.GeneratedTrees\n"
    + "set_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\n"
    + "def representatives : (n : Nat) → List (SimpleGraph (Fin n))\n" + cases
    + "\n  | _ => []\n" + equations + "\n"
    + "theorem complete_through13 : ∀ n, 0<n → n≤13 → TreeCover representatives n := by\n"
    + "  apply treeCover_of_leaf_closure representatives 13\n"
    + "  · unfold TreeCover\n    rw [reps_eq1]\n    exact oneVertexCover level1 (by rfl)\n"
    + f"  · intro n hn hk\n    have hcases : {disjunction} := by omega\n    rcases hcases with {pattern}\n"
    + branches + "\n"
    + "#print axioms complete_through13\nend Erdos580.GeneratedTrees\n")
