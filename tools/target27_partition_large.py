"""Split one numerical refutation into independent semantic summaries.
The original no_solution and graph conclusions retain their exact statements.
Python only proposes proof terms; no input proof is trusted.
"""
import argparse
import ast
import itertools
import sys
sys.setrecursionlimit(20000)
import re
from pathlib import Path

args=argparse.ArgumentParser()
args.add_argument("--case",default="Case_7_8")
args.add_argument("--threshold",type=int,default=384)
args=args.parse_args()
ns=args.case
p = Path("Generated")/(ns+".lean")
s = p.read_text()
def literal(name, typ):
    marker = f"def {name} : {typ} := "
    i = s.index(marker) + len(marker)
    j = s.index("\ndef ", i)
    return ast.literal_eval(s[i:j].strip())
clauses = [x[1:] for x in literal("clauseData", "List (List Nat)")]
groups = [x[1:] for x in literal("groupData", "List (List Nat)")]
program = literal("program", "List (List Nat)")
u = set(ast.literal_eval(re.search(r"def edgeUniverse : Finset Nat := \((\[[^\]]*\])",s)[1]))
m = int(re.search(r"theorem check_ok : checkedNumericPacked cs gs edgeUniverse (\d+) program",s)[1])
stack=[]
for row in program:
    op,*xs=row
    if op==0:
        stack.append((1,op,xs[0]))
    elif op==1:
        stack.append((1,op,xs))
    elif op==2:
        sub=stack.pop()
        stack.append((1+sub[0],op,*xs,sub))
    elif op==3:
        no=stack.pop(); yes=stack.pop()
        stack.append((1+yes[0]+no[0],op,xs[0],yes,no))
    else:
        raise ValueError(row)
assert len(stack)==1
def fs(xs):
    return f"({sorted(xs)} : List Nat).toFinset"
def par(x):
    return f"({x})"
def cert(n):
    size,op,*xs=n
    if op==0:
        return f"Cert.conflict ({fs(clauses[xs[0]])})"
    if op==1:
        return "Cert.bound ["+",".join(par(fs(groups[i])) for i in xs[0])+"]"
    if op==2:
        v,i,sub=xs
        return f"Cert.drop {v} ({fs(clauses[i])}) ({cert(sub)})"
    v,y,n=xs
    return f"Cert.split {v} ({cert(y)}) ({cert(n)})"
# This pilot checks the first 128 postorder summaries, not a full case.
# Each local check sees only the clauses it actually uses.
limit=10**9
pairs={tuple(sorted(c)):i for i,c in enumerate(clauses)}
used=set()
def needed(n):
    _,op,*xs=n
    if op==0:
        return {xs[0]}
    if op==1:
        return {pairs[tuple(sorted(p))] for i in xs[0] for p in itertools.combinations(groups[i],2)}
    if op==2:
        return {xs[1]}|needed(xs[2])
    return needed(xs[1])|needed(xs[2])
lines=[]
count=0
blocks=[]
joins=[]
def visit(n,S,P,frontier=False):
    global count
    size,op,*xs=n
    begin=len(lines)
    upper=frontier and size>args.threshold
    if size<=24:
        ids=sorted(needed(n))
        if count<limit:
            used.update(ids)
        local="["+",".join(fs(clauses[i]) for i in ids)+"]"
        sub="local_subset_nil cs.toList"
        for i in reversed(ids):
            sub=f"local_subset_cons clause{i}_mem ({sub})"
        proof=f"exact noCompletion_of_local_check cs.toList {local} {m} ({fs(S)}) ({fs(P)}) ({cert(n)}) ({sub}) (by decide +kernel)"
    elif op==2:
        v,i,sub=xs
        assert v in P
        child=visit(sub,S,P-{v},upper)
        if count<limit:
            used.add(i)
        proof=(f"apply noCompletion_drop cs.toList {m} ({fs(S)}) ({fs(P)}) {v} ({fs(clauses[i])})\n"
               f"  · exact clause{i}_mem\n  · decide +kernel\n  · exact {child}")
    elif op==3:
        v,y,n=xs
        assert v in P
        yes=visit(y,S|{v},P-{v},upper)
        no=visit(n,S,P-{v},upper)
        proof=(f"apply noCompletion_split cs.toList {m} ({fs(S)}) ({fs(P)}) {v}\n"
               f"  · exact {yes}\n  · exact {no}")
    else:
        raise ValueError(n)
    name=f"fragment{count}"
    count+=1
    lines.append(f"theorem {name} : NoCompletion cs.toList {m} ({fs(S)}) ({fs(P)}) := by\n  {proof}\n#print axioms {name}")
    if upper:
        joins.append(lines[-1])
    elif frontier:
        blocks.append((size,lines[begin:]))
    return name
root=visit(stack[0],set(),u,True)
start=s.index("theorem check_ok :")
header=s[:start].replace("import Erdos580.Packed\n","import Erdos580.Packed\nimport Target35Kernel.LocalRefutation\n",1)
# Keep the original clause and universe definitions in a shared module.
out=Path("GeneratedPartition")
out.mkdir(exist_ok=True)
header=re.sub(r"def program : List \(List Nat\) := .*?(?=\ndef cs :)", "", header, flags=re.S)
(out/"Data.lean").write_text(header+"\nend "+ns+"\n")
pre=f"namespace {ns}\nopen Erdos580.Refutation\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option warningAsError true\n"
def ids_of(ls):
    return sorted(set(map(int,re.findall(r"clause(\d+)_mem","\n".join(ls)))))
def memberships(ls):
    result=[]
    for i in ids_of(ls):
        row=[0]+clauses[i]
        result.append(f"theorem clause{i}_mem : {fs(clauses[i])} ∈ cs.toList := by\n  exact numeric_clause_mem clauseData {i} {row} (by decide +kernel)\n#print axioms clause{i}_mem")
    return result
# Disjoint subtrees share Data, but not other subtrees. All clause membership
# lemmas live in one common module, avoiding duplicate declaration names.
allfragments=[x for _,ls in blocks for x in ls]+joins
assert len(allfragments)==count
# Split the expensive membership declarations into separately compiled modules.
members=memberships(allfragments)
assert members
batch=32
parts=(len(members)+batch-1)//batch
for i in range(parts):
    (out/f"Mem{i}.lean").write_text("import GeneratedPartition.Data\n"+pre+"\n".join(members[i*batch:(i+1)*batch])+"\nend "+ns+"\n")
(out/"Membership.lean").write_text("\n".join(f"import GeneratedPartition.Mem{i}" for i in range(parts))+"\n")
(out/"membership-count.txt").write_text(str(parts)+"\n")
for j,(size,ls) in enumerate(blocks):
    (out/f"Block{j}.lean").write_text("import GeneratedPartition.Membership\n"+pre+"\n".join(ls)+"\nend "+ns+"\n")
# The final module contains the original graph conclusions, not new weakened statements.
end=s.index("theorem no_solution",start)
tail=s[end:]
old=f"packed_numeric_unsat cs gs edgeUniverse {m} program check_ok X hX hsize havoid"
new=f"noCompletion_root cs.toList {m} edgeUniverse X check_ok hX hsize havoid"
assert old in tail
tail=tail.replace(old,new)
imports="\n".join(f"import GeneratedPartition.Block{j}" for j in range(len(blocks)))
(out/"Final.lean").write_text(imports+"\nimport GeneratedPartition.Membership\n"+pre+"\n".join(joins)+f"\ntheorem check_ok : NoCompletion cs.toList {m} ∅ edgeUniverse := by\n  exact {root}\n"+tail)
# Pilot the largest three independent blocks, not just consecutive easy rows.
selected=sorted(range(len(blocks)),key=lambda j:blocks[j][0],reverse=True)[:3]
assert selected
(out/"pilot.txt").write_text("\n".join(str(j) for j in selected)+"\n")
print(f"Partitioned {stack[0][0]} nodes into {len(blocks)} independent subtrees and {len(joins)} join declarations; pilot indices {selected}",flush=True)
