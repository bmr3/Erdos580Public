"""Resume Case_14_8 without altering any previously accepted source or proposition.

Restore the original 1,362 audited subtrees from immutable Actions artifacts.
Only the remaining proof terms and the unproved root get an explicit congruence
fallback when two presentations of the same finite set are not definitionally equal.
The Python assertions are preflight checks; Lean must check each generated proof.
"""
import argparse
import ast
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys

CASE = "Case_14_8"
N = 2619
OLD = 1362
SRC = Path("GeneratedPartition")
OUT = Path(".lake/build/lib/lean/GeneratedPartition")
REPORT = Path("kernel-reports")
PROGRESS = Path("partition-progress")
AUDIT = Path(__file__).with_name("target27_partition_audit_generic.py")

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def one(root, name):
    found = list(root.rglob(name))
    assert len(found) == 1, (root, name, found)
    return found[0]

def audit(source, log):
    subprocess.run([sys.executable, str(AUDIT), CASE, str(source), str(log)], check=True)

def checked_hash(root, name, suffix):
    return one(root, name + suffix).read_text().split()[0]

def restore_membership(root):
    assert one(root, "membership-pass.txt").read_text().strip() == "PASS ALL MEMBERSHIP MODULES"
    count = int((SRC / "membership-count.txt").read_text())
    assert count == 204
    for name in ["Data"] + [f"Mem{i}" for i in range(count)] + ["Membership"]:
        p = SRC / (name + ".lean")
        assert sha(p) == sha(one(root, p.name)), name
        o = one(root, name + ".olean")
        log = one(root, name + ".log")
        if name not in {"Data", "Membership"}:
            assert sha(o) == checked_hash(root, name, ".olean.sha256"), name
            audit(p, log)
        else:
            assert not re.search(r"error:|sorryAx|declaration uses .sorry.", log.read_text()), name
        shutil.copy2(o, OUT / o.name)
        shutil.copy2(log, REPORT / log.name)

def restore_blocks(roots, expected, existing=None):
    accepted = set() if existing is None else set(existing)
    initial = len(accepted)
    for root in roots:
        rows = list(map(int, one(root, "accepted.txt").read_text().split()))
        assert len(rows) == len(set(rows)), root
        for i in rows:
            assert 0 <= i < N and i not in accepted, (root, i)
            name = f"Block{i}"
            p = SRC / (name + ".lean")
            o = one(root, name + ".olean")
            l = one(root, name + ".log")
            hs = checked_hash(root, name, ".sha256")
            ho = checked_hash(root, name, ".olean.sha256")
            assert sha(p) == hs and sha(o) == ho, (root, name)
            audit(p, l)
            shutil.copy2(o, OUT / o.name)
            shutil.copy2(l, REPORT / l.name)
            (PROGRESS / (name + ".sha256")).write_text(hs + "\n")
            (PROGRESS / (name + ".olean.sha256")).write_text(ho + "\n")
            accepted.add(i)
    assert len(accepted) - initial == expected, (len(accepted), initial, expected)
    return accepted

# The generator represents S and P by sorted literal lists of natural numbers.
thm = re.compile(r"^theorem (fragment\d+) : NoCompletion cs\.toList (\d+) \(\((\[[^\]]*\]) : List Nat\)\.toFinset\) \(\((\[[^\]]*\]) : List Nat\)\.toFinset\) := by$")
apply = re.compile(r"^  apply noCompletion_(drop|split) cs\.toList \d+ \(\(\[[^\]]*\] : List Nat\)\.toFinset\) \(\(\[[^\]]*\] : List Nat\)\.toFinset\) (\d+)(?: |$)")
child = re.compile(r"^  · exact (fragment\d+)$")

def literal(xs):
    return f"(({xs} : List Nat).toFinset)"

def terms(p):
    m = thm.fullmatch(p)
    if m:
        name, target, s, pp = m.groups()
        return name, int(target), ast.literal_eval(s), ast.literal_eval(pp)

def repair(accepted):
    blocks = [SRC / f"Block{i}.lean" for i in range(N)]
    root = SRC / "Root.lean"
    all_paths = blocks + [root]
    statements = {}
    for p in all_paths:
        for line in p.read_text().splitlines():
            v = terms(line)
            if v:
                name, t, s, pp = v
                assert name not in statements, name
                statements[name] = t, s, pp

    fallback_count = 0
    for p in [p for i,p in enumerate(blocks) if i not in accepted] + [root]:
        original = p.read_text()
        out = []
        parent = None
        op = None
        nchild = 0
        repairs = 0
        for line in original.splitlines():
            v = terms(line)
            if v:
                parent = v
                op = None
                nchild = 0
            a = apply.match(line)
            if a:
                op, vertex = a.group(1), int(a.group(2))
                nchild = 0
            c = child.fullmatch(line)
            if c and op:
                assert parent is not None
                _, t, s, pp = parent
                ch = c[1]
                ct, cs, cp = statements[ch]
                assert ct == t
                yes = op == "split" and nchild == 0
                expected_s = set(s) | ({vertex} if yes else set())
                expected_p = set(pp) - {vertex}
                assert set(cs) == expected_s and set(cp) == expected_p, (p, ch, parent)
                nchild += 1
                exp_s = f"(insert {vertex} {literal(s)})" if yes else literal(s)
                exp_p = f"({literal(pp)}.erase {vertex})"
                # Only exact failure reaches the independently kernel-decided equalities.
                # Eq.mp transports the original theorem through the two equalities.
                out.extend([
                    "  · first",
                    f"    | exact {ch}",
                    f"    | have hs : {literal(cs)} = {exp_s} := by decide +kernel",
                    f"      have hp : {literal(cp)} = {exp_p} := by decide +kernel",
                    f"      exact Eq.mp (Eq.trans (congrArg (fun A : Finset Nat => NoCompletion cs.toList {t} A {literal(cp)}) hs) (congrArg (fun B : Finset Nat => NoCompletion cs.toList {t} {exp_s} B) hp)) {ch}",
                ])
                repairs += 1
            else:
                out.append(line)
        patched = "\n".join(out) + "\n"
        # These alternatives intentionally remain unused when the direct proof works.
        # Scope the diagnostic-only change to NEW modules; keep warningAsError and
        # all kernel proof checks, reports, and other linters unchanged.
        if repairs:
            marker = "set_option warningAsError true\n"
            assert patched.count(marker) == 1, p
            patched = patched.replace(marker, marker + "set_option linter.unreachableTactic false\n", 1)
        assert [x for x in original.splitlines() if x.startswith(("theorem ", "#print axioms "))] == [x for x in patched.splitlines() if x.startswith(("theorem ", "#print axioms "))]
        p.write_text(patched)
        fallback_count += repairs
    print("Proof-term congruence fallbacks:", fallback_count)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["prepare", "merge"])
    parser.add_argument("--membership", type=Path)
    parser.add_argument("--first", type=Path)
    parser.add_argument("--second", type=Path)
    parser.add_argument("--shards", type=Path)
    a = parser.parse_args()
    for p in (OUT, REPORT, PROGRESS):
        p.mkdir(parents=True, exist_ok=True)
    assert len(list(SRC.glob("Block*.lean"))) == N
    if a.mode == "prepare":
        restore_membership(a.membership)
        accepted = restore_blocks(sorted(a.first.iterdir()), 307)
        accepted = restore_blocks(sorted(a.second.iterdir()), OLD - 307, accepted)
        assert len(accepted) == OLD and 605 not in accepted
        repair(accepted)
        for i in accepted:
            name = f"Block{i}"
            assert sha(SRC / (name + ".lean")) == (PROGRESS / (name + ".sha256")).read_text().split()[0]
        (PROGRESS / "accepted.txt").write_text("\n".join(map(str,sorted(accepted)))+"\n")
        print(f"PASS PRIOR {len(accepted)}/{N}; unproved blocks {N-len(accepted)}")
    else:
        base = set(map(int,(PROGRESS / "accepted.txt").read_text().split()))
        assert len(base) == OLD + 1 and 605 in base
        for i in sorted(base):
            n = f"Block{i}"
            assert sha(SRC / (n+".lean")) == (PROGRESS / (n+".sha256")).read_text().split()[0]
            assert sha(OUT / (n+".olean")) == (PROGRESS / (n+".olean.sha256")).read_text().split()[0]
            audit(SRC / (n+".lean"), REPORT / (n+".log"))
        accepted = restore_blocks(sorted(a.shards.iterdir()), N-len(base), base)
        assert accepted == set(range(N))
        assert len(list(OUT.glob("Block*.olean"))) == N
        (PROGRESS / "accepted.txt").write_text("\n".join(map(str,sorted(accepted)))+"\n")
        print(f"PASS EXACT UNION {len(accepted)}/{N}")

if __name__ == "__main__":
    main()
