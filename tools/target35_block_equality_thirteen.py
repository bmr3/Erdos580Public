"""Generate independent blocks for the exact original equality table."""
from pathlib import Path
import networkx as nx

n=13
chunk=8
size=sum(1 for _ in nx.nonisomorphic_trees(n))
blocks=(size+chunk-1)//chunk
p=Path("GeneratedEquality/Order13.lean")
s=p.read_text()
head,tail=s.split("theorem equality_layouts13 :",1)
header,data=head.split("namespace Erdos580.GeneratedEquality\n",1)
Path("GeneratedEquality/Order13Data.lean").write_text(header+"import Target35Kernel.EqualityBlocks\nnamespace Erdos580.GeneratedEquality\n"+data+"end Erdos580.GeneratedEquality\n")
for i in range(blocks):
    text=f"""import GeneratedEquality.Order13Data
namespace Erdos580.GeneratedEquality
open Erdos580.Equality Erdos580.Target35Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem equality13_block{i} :
    checkLayoutBlock (by decide : 0 < 13) es13 rs13 ({i}*{chunk})
      (min {chunk} (es13.size-{i}*{chunk})) = true := by
  decide +kernel
#print axioms equality13_block{i}
end Erdos580.GeneratedEquality
"""
    Path(f"GeneratedEquality/Order13Block{i}.lean").write_text(text)
imports="\n".join(f"import GeneratedEquality.Order13Block{i}" for i in range(blocks))
cases=" ∨ ".join(f"b = {i}" for i in range(blocks))
pattern=" | ".join("rfl" for _ in range(blocks))
branches="\n".join(f"  · exact equality13_block{i}" for i in range(blocks))
p.write_text(imports+f"""
namespace Erdos580.GeneratedEquality
open Erdos580.Equality Erdos580.Target35Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem equality_layouts13 : LayoutTableOK (by decide : 0<13) es13 rs13 := by
  apply layout_table_of_blocks (by decide) es13 rs13 {chunk} (by decide) (by decide +kernel)
  intro b hb
  have hs : es13.size = {size} := by decide +kernel
  rw [hs] at hb
  have hcases : {cases} := by omega
  rcases hcases with {pattern}
{branches}
#print axioms equality_layouts13
end Erdos580.GeneratedEquality
""")
print(f"Generated {blocks} equality blocks, {size} rows")
