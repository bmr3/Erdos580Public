"""Require a successful Lean process AND all eleven axiom reports."""
import re
import sys
from pathlib import Path
name = sys.argv[1]
s = Path(sys.argv[2]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = ["tables_ok","check_ok","witness_parse_ok","witness_ok",
         "fixed_size","universe_eq","fixed_complete","no_solution",
         "no_graph","no_labeled_graph","no_unlabeled_graph"]
if re.search(r"error:|sorryAx|declaration uses .sorry.",s):
    raise SystemExit("Lean diagnostic failure: "+name)
for n in names:
    m = re.search(r"'" + re.escape(name+"."+n) +
        r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.S)
    if not m:
        raise SystemExit("Missing report: "+name+"."+n)
    axioms = {x.strip() for x in (m.group(1) or "").split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit("Forbidden axioms: "+repr(axioms-allowed))
print("PASS "+name+" (11 axiom reports)")
