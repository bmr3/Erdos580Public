"""Replay the finite tree coverage and equality certificates in the kernel.
Pilot through tree order 9, with no dependency on native proofs of Target27.
The existing source generators are reused verbatim except for the finite range,
transparent data definitions, and the proof tactic.
"""
import argparse
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("--max-order", type=int, default=9)
args = p.parse_args()
K = args.max_order
assert 2 <= K <= 17
root = Path(__file__).resolve().parent

def run_generator(name, changes):
    src = (root/name).read_text()
    for a,b in changes:
        assert a in src, (name,a)
        src = src.replace(a,b)
    assert "native_decide" not in src, name
    exec(compile(src, str(root/name), "exec"), {"__name__":"__main__"})

# Replace range endpoints first; use a sentinel so old upper limit 13
# does not accidentally change the replacement endpoint.
run_generator("generate_tree_witnesses.py", [
    ("range(1,14)", f"range(1,{K+1})"),
    ("range(1,13)", f"range(1,{K})"),
    ("{'def' if n == 1 else 'opaque'}", "def"),
    ('f"opaque rows', 'f"def rows'),
    ("by native_decide","by decide +kernel"),
    ("complete_through13",f"complete_through{K}"),
    ("n≤13",f"n≤{K}"),
    ("representatives 13",f"representatives {K}"),
    ('["rfl"]*12',f'["rfl"]*{K-1}'),
])
run_generator("generate_equality_layouts.py", [
    ("range(2,14)",f"range(2,{K+1})"),
    ("by native_decide","by decide +kernel"),
])
# The original equality assembly names and statements use 13 as a
# literal upper bound, not a mathematical constant of a reduction.
src = (root/"assemble_equality.py").read_text()
src = src.replace("range(2,14)", "RANGE_LIMIT")
src = src.replace('["rfl"]*12',f'["rfl"]*{K-1}')
src = src.replace("13",str(K)).replace("RANGE_LIMIT",f"range(2,{K+1})")
src = src.replace("by native_decide","by decide +kernel")
assert "native_decide" not in src
exec(compile(src,str(root/"assemble_equality.py"),"exec"),{"__name__":"__main__"})
# Expose all three finite table premises, not just the final assembly.
for n in range(2,K+1):
    path = Path("GeneratedEquality/All.lean")
    s = path.read_text()
    s = s.replace("end Erdos580.GeneratedEquality",f"#print axioms same_rows{n}\n#print axioms cover{n}\nend Erdos580.GeneratedEquality")
    path.write_text(s)
print(f"Generated strict coverage and equality proof inputs through {K}")
