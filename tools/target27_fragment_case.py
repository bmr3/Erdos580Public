"""Split one numerical refutation into independent semantic summaries.
The original no_solution and graph conclusions retain their exact statements.
Python only proposes proof terms; no input proof is trusted.
"""
import ast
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
lines=[]
count=0
def visit(n,S,P):
    global count
    size,op,*xs=n
    if size<=24:
        proof=f"exact noCompletion_of_check cs.toList {m} ({fs(S)}) ({fs(P)}) ({cert(n)}) (by decide +kernel)"
    elif op==2:
        v,i,sub=xs
        assert v in P
        child=visit(sub,S,P-{v})
        proof=(f"apply noCompletion_drop cs.toList {m} ({fs(S)}) ({fs(P)}) {v} ({fs(clauses[i])})\n"
               f"  · decide +kernel\n  · decide +kernel\n  · exact {child}")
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
end=s.index("theorem no_solution",start)
s=s[:start]+"\n".join(lines)+f"\ntheorem check_ok : NoCompletion cs.toList {m} ∅ edgeUniverse := by\n  exact {root}\n"+s[end:]
old=f"packed_numeric_unsat cs gs edgeUniverse {m} program check_ok X hX hsize havoid"
new=f"noCompletion_root cs.toList {m} edgeUniverse X check_ok hX hsize havoid"
assert old in s
s=s.replace(old,new).replace("import Erdos580.Packed\n","import Erdos580.Packed\nimport Target35Kernel.FragmentedRefutation\n",1)
p.write_text(s)
print(f"Generated {count} semantic summaries from {stack[0][0]} nodes; not yet verified",flush=True)
