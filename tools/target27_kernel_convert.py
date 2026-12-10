"""Convert the original 84 certificate modules in a disposable checkout.
No mathematical statement or certificate data is changed.
Run from lean/ after emit_packed.py and emit_graph_witness.py.
"""
from pathlib import Path
import re

paths = sorted(Path("Generated").glob("Case_*.lean"))
assert len(paths) == 84, len(paths)
for p in paths:
    s = p.read_text()
    assert s.count("by native_decide") == 7, (p,s.count("by native_decide"))
    s = s.replace("by native_decide", "by decide +kernel")
    # Audit every computational premise and each semantic conclusion.
    ns = p.stem
    names = ["tables_ok","check_ok","witness_parse_ok","witness_ok",
             "fixed_size","universe_eq","fixed_complete","no_solution",
             "no_graph","no_labeled_graph","no_unlabeled_graph"]
    existing = set(re.findall(r"(?m)^#print axioms (\w+)", s))
    missing = "\n".join("#print axioms "+n for n in names if n not in existing)
    s = s.replace(f"end {ns}\n", missing+f"\nend {ns}\n")
    assert not re.search(r"\bnative_decide\b|\+native|\bsorry\b|\badmit\b",s)
    p.write_text(s)

# GraphEncoding is a genuine transitive dependency of all 84 cases.
p = Path("Erdos580/GraphEncoding.lean")
s = p.read_text()
assert s.count("native_decide") == 2
s = "set_option maxRecDepth 100000\n" + s if not s.startswith("import ") else s.replace("namespace Erdos580.GraphConnection","set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace Erdos580.GraphConnection",1)
s = s.replace("native_decide","decide +kernel")
p.write_text(s)
print("Prepared all 84 certificate modules and GraphEncoding for kernel verification")
