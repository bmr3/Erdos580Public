"""Audit declarations by exact prefix identity, not merely a green job."""
import re
import sys
from pathlib import Path
src, log = map(Path, sys.argv[1:3])
i = int(src.stem.removeprefix("Prefix"))
expected = {f"joined{i}_{j}_exists" for j in range(16)} | {f"joinedPrefix{i}"}
names = re.findall(r"(?m)^#print axioms (\w+)$", src.read_text())
assert len(names) == 17 and set(names) == expected, (src,names)
s = log.read_text()
assert not re.search(r"error[:(]|sorryAx|declaration uses .sorry.", s), src
for n in names:
    m = re.search(r"'Erdos580\.Target35Kernel\."+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", s, re.S)
    assert m, n
    assert {a.strip() for a in (m.group(1) or "").split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"}, n
print(f"PASS Prefix{i} (17 audited declarations)")
