import re,sys
from pathlib import Path
src,log=map(Path,sys.argv[1:])
names=re.findall(r"(?m)^#print axioms (\w+)$",src.read_text())
assert names and len(names)==len(set(names)),src
if src.stem.startswith("Source"):
    assert sum("_attach" in n for n in names)==11
    assert sum(n.endswith("_covered") for n in names)==1
s=log.read_text()
for n in names:
    m=re.search(r"'Erdos580\.GeneratedTrees\."+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.S)
    assert m,(src,n)
    assert {a.strip() for a in (m.group(1) or "").split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"},n
print(f"PASS {src.stem}: {len(names)} declarations")
