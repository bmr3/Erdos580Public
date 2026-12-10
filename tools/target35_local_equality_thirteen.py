"""Generate small literal equality tables, never evaluating global arrays
inside LayoutOK. Concatenation is justified by a separate Lean theorem."""
from pathlib import Path
import re
root=Path(__file__).resolve().parent
src=(root/"generate_equality_layouts.py").read_text()
assert src.count("range(2,14)")==1 and src.count("range(0,len(gs),64)")==1 and src.count("i//64")==1 and src.count("i:i+64")==2
src=src.replace("range(2,14)","range(13,14)").replace("range(0,len(gs),64)","range(0,len(gs),8)").replace("i//64","i//8").replace("i:i+64","i:i+8").replace("by native_decide","by decide +kernel")
exec(compile(src,str(root/"generate_equality_layouts.py"),"exec"),{"__name__":"__main__"})
path=Path("GeneratedEquality/Order13.lean")
s=path.read_text()
head=s.split("theorem equality_layouts13 :",1)[0]
data=head.replace("import Erdos580.EqualityLayoutCheck","import Target35Kernel.LocalEquality")
(Path("GeneratedEquality/Order13Data.lean")).write_text(data+"end Erdos580.GeneratedEquality\n")
for i in range(163):
    assert f"def es13_{i} :" in data and f"def rs13_{i} :" in data
    (path.parent/f"Order13Local{i}.lean").write_text(f"""import GeneratedEquality.Order13Data
namespace Erdos580.GeneratedEquality
open Erdos580.Equality Erdos580.Target35Kernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem equality13_local{i} : LayoutTableOK (by decide : 0 < 13) es13_{i} rs13_{i} := by decide +kernel
#print axioms equality13_local{i}
end Erdos580.GeneratedEquality
""")
# Build a left-associated proof chain matching the array concatenation.
imports="\n".join(f"import GeneratedEquality.Order13Local{i}" for i in range(163))
lines=[imports,"namespace Erdos580.GeneratedEquality","open Erdos580.Equality Erdos580.Target35Kernel",
       "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
for i in range(1,163):
    xs=" ++ ".join(f"es13_{j}" for j in range(i))
    rs=" ++ ".join(f"rs13_{j}" for j in range(i))
    prev="equality13_local0" if i==1 else f"equality13_prefix{i-1}"
    lines += [f"theorem equality13_prefix{i} : LayoutTableOK (by decide : 0 < 13) ({xs} ++ es13_{i}) ({rs} ++ rs13_{i}) := by",
              f"  exact layout_table_append (by decide) ({xs}) es13_{i} ({rs}) rs13_{i} {prev} equality13_local{i}"]
lines += ["theorem equality_layouts13 : LayoutTableOK (by decide : 0 < 13) es13 rs13 := equality13_prefix162",
          "#print axioms equality_layouts13","end Erdos580.GeneratedEquality"]
path.write_text("\n".join(lines)+"\n")
print("Generated 163 literal local layout tables and a deductive assembly")
