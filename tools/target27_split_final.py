"""Split only the previously generated final assembly; no theorem statement changes.
The eleven original axiom reports are retained, including the root and final
graph conclusions. Intermediate join reports are redundant with the root audit.
"""
from pathlib import Path
import re
p=Path("GeneratedPartition/Final.lean")
s=p.read_text()
marker="theorem no_solution"
assert s.count(marker)==1
head,tail=s.split(marker,1)
assert "#print axioms check_ok" in tail
head,removed=re.subn(r"(?m)^#print axioms fragment\d+\n","",head)
assert removed>0
ns="namespace Case_7_8\n"
assert head.count(ns)==1
pre=head.split(ns,1)[1].split("theorem fragment",1)[0]
assert "set_option warningAsError true" in pre
Path("GeneratedPartition/Root.lean").write_text(head+"\nend Case_7_8\n")
p.write_text("import GeneratedPartition.Root\n"+ns+pre+marker+tail)
print(f"Separated root proof from original graph claims; omitted {removed} redundant intermediate reports, retaining final transitive audit")
