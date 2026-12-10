"""Keep numerical root and graph conclusions in separate modules."""
import sys,re
from pathlib import Path
ns=sys.argv[1]
p=Path("GeneratedPartition/Final.lean")
s=p.read_text()
assert s.count("theorem no_solution")==1
head,tail=s.split("theorem no_solution",1)
assert "#print axioms check_ok" in tail
head=re.sub(r"(?m)^#print axioms fragment\d+\n","",head)
pre=head.split("namespace "+ns+"\n",1)[1].split("theorem fragment",1)[0]
assert "set_option warningAsError true" in pre
Path("GeneratedPartition/Root.lean").write_text(head+"\n#print axioms check_ok\nend "+ns+"\n")
p.write_text("import GeneratedPartition.Root\nnamespace "+ns+"\n"+pre+"theorem no_solution"+tail)
