import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
for name in sys.argv[2:]:
    m=re.search(r"'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.S)
    assert m,name
    assert {a.strip() for a in (m.group(1) or "").split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"},name
    print("PASS "+name)
