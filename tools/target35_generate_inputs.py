"""Generate strict Lean inputs without cascading range substitutions.

The historical generator is retained for reproducible old checkpoints.
New runs use simultaneous substitutions and may generate only the requested
equality order, independently of the expensive attachment enumeration.
All mathematical claims still require Lean checks.
"""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def replace_once(src, changes):
    mapping = dict(changes)
    assert len(mapping) == len(changes)
    for key in mapping:
        assert key in src, key
    pattern = re.compile("|".join(re.escape(key) for key in sorted(mapping, key=len, reverse=True)))
    return pattern.sub(lambda m: mapping[m.group(0)], src)

def tree_ranges(src, k):
    return replace_once(src, [
        ("range(1,14)", f"range(1,{k+1})"),
        ("range(1,13)", f"range(1,{k})"),
    ])

def check_ranges():
    # Regression test against the original order-12 failure and all
    # future endpoints. Also check the actual source counts.
    original = (ROOT/"generate_tree_witnesses.py").read_text()
    assert original.count("range(1,14)") == 3
    assert original.count("range(1,13)") == 4
    for k in range(2,18):
        source = tree_ranges(original,k)
        assert source.count(f"range(1,{k+1})") == 3, k
        assert source.count(f"range(1,{k})") == 4, k
        assert tree_ranges("range(1,14) range(1,13)",k) == f"range(1,{k+1}) range(1,{k})"
    print("PASS: non-cascading tree range regression checks for orders 2–17",flush=True)

def execute(src, name):
    assert "native_decide" not in src, name
    exec(compile(src,str(ROOT/name),"exec"),{"__name__":"__main__"})

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--max-order",type=int,required=True)
    p.add_argument("--equality-only",action="store_true")
    args=p.parse_args()
    k=args.max_order
    assert 2<=k<=17
    check_ranges()
    if not args.equality_only:
        src=tree_ranges((ROOT/"generate_tree_witnesses.py").read_text(),k)
        src=replace_once(src,[
            ("{'def' if n == 1 else 'opaque'}","def"),
            ('f"opaque rows','f"def rows'),
            ("by native_decide","by decide +kernel"),
            ("complete_through13",f"complete_through{k}"),
            ("n≤13",f"n≤{k}"),
            ("representatives 13",f"representatives {k}"),
            ('["rfl"]*12',f'["rfl"]*{k-1}'),
        ])
        execute(src,"generate_tree_witnesses.py")
        assert {p.name for p in Path("GeneratedTrees").glob("Level*.lean")} >= {f"Level{n}.lean" for n in range(1,k+1)}
        assert {p.name for p in Path("GeneratedTrees").glob("Closure*.lean")} >= {f"Closure{n}.lean" for n in range(1,k)}
    start=k if args.equality_only else 2
    src=replace_once((ROOT/"generate_equality_layouts.py").read_text(),[
        ("range(2,14)",f"range({start},{k+1})"),
        ("by native_decide","by decide +kernel"),
    ])
    execute(src,"generate_equality_layouts.py")
    assert Path(f"GeneratedEquality/Order{k}.lean").is_file()
    if not args.equality_only:
        src=replace_once((ROOT/"assemble_equality.py").read_text(),[
            ("range(2,14)",f"range(2,{k+1})"),
            ('["rfl"]*12',f'["rfl"]*{k-1}'),
            ("13",str(k)),
            ("by native_decide","by decide +kernel"),
        ])
        execute(src,"assemble_equality.py")
        path=Path("GeneratedEquality/All.lean")
        s=path.read_text()
        reports="\n".join(f"#print axioms {stem}{n}" for n in range(2,k+1) for stem in ("same_rows","cover"))
        path.write_text(s.replace("end Erdos580.GeneratedEquality",reports+"\nend Erdos580.GeneratedEquality"))
    print(f"Generated strict {'equality-only' if args.equality_only else 'tree and equality'} inputs at order {k}; no Lean claims yet",flush=True)

if __name__=="__main__":
    main()
