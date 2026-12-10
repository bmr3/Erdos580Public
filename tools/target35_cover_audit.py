"""Audit exact declarations and case identities for each generated module."""
import re
import sys
from pathlib import Path
src, log = map(Path,sys.argv[1:3])
source = src.read_text()
data = log.read_text()
names = re.findall(r"(?m)^#print axioms (\w+)$",source)
assert names and len(names)%2==0,src
assert len(names)==len(set(names)),src
for name in names:
    m=re.search(r"'Erdos580\.Target35Kernel\."+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",data,re.S)
    assert m,name
    assert {a.strip() for a in (m.group(1) or "").split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"},name
assert not re.search(r"error[:(]|sorryAx|declaration uses .sorry.",data),src
assert {n.removesuffix("_checked") for n in names if n.endswith("_checked")} == {n.removesuffix("_bound") for n in names if n.endswith("_bound")}
for n in names:
    if n.endswith("_checked"):
        print(n.removesuffix("_checked"))
