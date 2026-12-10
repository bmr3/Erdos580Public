"""Split one numerical refutation into independent semantic summaries.
The original no_solution and graph conclusions retain their exact statements.
Python only proposes proof terms; no input proof is trusted.
"""
import ast
import itertools
import re
from pathlib import Path

p = Path("Generated/Case_7_8.lean")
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
limit=128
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
def visit(n,S,P):
    global count
    size,op,*xs=n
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
        child=visit(sub,S,P-{v})
        if count<limit:
            used.add(i)
        proof=(f"apply noCompletion_drop cs.toList {m} ({fs(S)}) ({fs(P)}) {v} ({fs(clauses[i])})\n"
               f"  · exact clause{i}_mem\n  · decide +kernel\n  · exact {child}")
    elif op==3:
        v,y,n=xs
        assert v in P
        yes=visit(y,S|{v},P-{v})
        no=visit(n,S,P-{v})
        proof=(f"apply noCompletion_split cs.toList {m} ({fs(S)}) ({fs(P)}) {v}\n"
               f"  · exact {yes}\n  · exact {no}")
    else:
        raise ValueError(n)
    name=f"fragment{count}"
    count+=1
    lines.append(f"theorem {name} : NoCompletion cs.toList {m} ({fs(S)}) ({fs(P)}) := by\n  {proof}\n#print axioms {name}")
    return name
root=visit(stack[0],set(),u)
start=s.index("theorem check_ok :")
header=s[:start].replace("import Erdos580.Packed\n","import Erdos580.Packed\nimport Target35Kernel.LocalRefutation\n",1)
members=[]
for i in sorted(used):
    row=[0]+clauses[i]
    members.append(f"theorem clause{i}_mem : {fs(clauses[i])} ∈ cs.toList := by\n  exact numeric_clause_mem clauseData {i} {row} (by decide +kernel)\n#print axioms clause{i}_mem")
out=Path("Generated/LocalFragmentPilot.lean")
out.write_text(header+"\n".join(members+lines[:limit])+"\nend Case_7_8\n")
print(f"Generated {limit} real local fragments with {len(used)} reusable membership proofs; full case not claimed",flush=True)
