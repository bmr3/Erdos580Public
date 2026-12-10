import re
import sys
from pathlib import Path
src, log, rules=map(Path,sys.argv[1:])
names=re.findall(r"(?m)^#print axioms (fragment\d+)$",src.read_text())
assert names and len(names)==len(set(names))
def verify(s,name):
    m=re.search(r"'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.S)
    assert m,name
    assert {a.strip() for a in (m.group(1) or "").split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"},name
for name in names:
    verify(log.read_text(),"Case_7_8."+name)
for name in ("noCompletion_of_check","noCompletion_drop","noCompletion_split","noCompletion_root","noCompletion_pilot"):
    verify(rules.read_text(),"Erdos580.Refutation."+name)
print(f"PASS: {len(names)} fragments and five semantic rule declarations")
