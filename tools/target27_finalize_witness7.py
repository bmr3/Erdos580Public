"""Use the unchanged graph conclusion with the already compiled root.
Do not omit any original final axiom report."""
from pathlib import Path
import re
p=Path("GeneratedPartition/Final.lean")
s=p.read_text()
assert s.startswith("import GeneratedPartition.Root\n")
s=s.replace("import GeneratedPartition.Root\n","import GeneratedPartition.Root\nimport GeneratedWitness7.All\n",1)
for name in ("coreEdges","fixedEdges"):
    s,n=re.subn(r"(?m)^def "+name+r" : [^\n]+\n","",s)
    assert n==1,name
s,n=re.subn(r"(?m)^(theorem witness_ok : [^\n]+) := by decide \+kernel$",r"\1 := by\n  exact witness_checked",s)
assert n==1
p.write_text(s)
