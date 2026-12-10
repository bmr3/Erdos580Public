"""Audit exactly the declarations requested by one partition module."""
import sys,re
from pathlib import Path
ns,src,log=sys.argv[1:]
names=re.findall(r"(?m)^#print axioms (\w+)$",Path(src).read_text())
assert names and len(set(names))==len(names),src
s=Path(log).read_text()
assert not re.search(r"error:|sorryAx|declaration uses .sorry.",s),src
for n in names:
    m=re.search(r"'"+re.escape(ns+"."+n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.S)
    assert m,(src,n)
    assert {a.strip() for a in (m.group(1) or "").split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"},n
print(f"PASS {ns} {Path(src).stem}: {len(names)} declarations")
