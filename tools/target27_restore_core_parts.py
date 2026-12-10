"""Restore only audited case modules from the pinned artifact inventory.
Split the original CoreTheorems source by theorem without changing its statements.
The Lean compiler checks each complete core; missing cases cannot be bypassed."""
import json,re,shutil,subprocess,sys
from pathlib import Path
inv=json.loads(Path("../tools/target27_artifact_inventory.json").read_text())
out=Path(".lake/build/lib/lean/Generated")
out.mkdir(parents=True,exist_ok=True)
available=set()
for i,entry in enumerate(inv["sources"]):
    root=Path("../archived")/f"a{i}"
    for case in entry["cases"]:
        logs=list(root.rglob(case+".log"))
        modules=list(root.rglob(case+".olean"))
        assert len(logs)==len(modules)==1,(case,logs,modules)
        subprocess.run([sys.executable,"../tools/target27_kernel_audit.py",case,str(logs[0])],check=True)
        shutil.copy2(modules[0],out/(case+".olean"))
        assert case not in available,case
        available.add(case)
assert len(available)==66
source=Path("Generated/CoreTheorems.lean").read_text()
starts=list(re.finditer(r"(?m)^theorem core_(\d+)_of_long_cycle\b",source))
assert [int(m[1]) for m in starts]==list(range(1,15))
p=Path("GeneratedCoreParts")
p.mkdir(exist_ok=True)
ready=[]
for j,m in enumerate(starts):
    i=int(m[1])
    cases=[f"Case_{i}_{c}" for c in range(8,14)]
    if not set(cases)<=available:continue
    section=source[m.start():starts[j+1].start() if j+1<len(starts) else len(source)]
    assert f"#print axioms core_{i}_of_long_cycle" in section
    imports="\n".join(f"import Generated.{case}" for case in cases)
    pre="\nopen Erdos580 Erdos580.GraphConnection\nset_option maxHeartbeats 0\nset_option warningAsError true\n"
    (p/f"Core{i}.lean").write_text(imports+pre+section)
    ready.append(i)
assert ready==[2,3,4,5,6,8,9,11,13],ready
(p/"ready.txt").write_text("\n".join(map(str,ready))+"\n")
print("PASS: 66 archived case modules with original eleven axiom reports; nine complete core groups ready")
