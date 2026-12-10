"""Audit every expected declaration in a compiled partition module."""
import sys,re
from pathlib import Path
src,log=map(Path,sys.argv[1:])
names=re.findall(r"(?m)^#print axioms (\w+)$",src.read_text())
assert names and len(set(names))==len(names),src
s=log.read_text()
for n in names:
    m=re.search(r"'Case_7_8\."+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.S)
    assert m,(src,n)
    assert {a.strip() for a in (m.group(1) or "").split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"},n
print(f"PASS {src.stem}: {len(names)} declarations")
