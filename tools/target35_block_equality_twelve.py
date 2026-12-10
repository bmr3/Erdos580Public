"""Generate independent blocks for the exact original equality table."""
from pathlib import Path
import networkx as nx

n=12
chunk=8
size=sum(1 for _ in nx.nonisomorphic_trees(n))
blocks=(size+chunk-1)//chunk
p=Path("GeneratedEquality/Order12.lean")
s=p.read_text()
head,tail=s.split("theorem equality_layouts12 :",1)
header,data=head.split("namespace Erdos580.GeneratedEquality\n",1)
Path("GeneratedEquality/Order12Data.lean").write_text(header+"import Target35Kernel.EqualityBlocks\nnamespace Erdos580.GeneratedEquality\n"+data+"end Erdos580.GeneratedEquality\n")
for i in range(blocks):
    text=f"""import GeneratedEquality.Order12Data
namespace Erdos580.GeneratedEquality
open Erdos580.Equality Erdos580.Target35Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem equality12_block{i} :
    checkLayoutBlock (by decide : 0 < 12) es12 rs12 ({i}*{chunk})
      (min {chunk} (es12.size-{i}*{chunk})) = true := by
  decide +kernel
#print axioms equality12_block{i}
end Erdos580.GeneratedEquality
"""
    Path(f"GeneratedEquality/Order12Block{i}.lean").write_text(text)
imports="\n".join(f"import GeneratedEquality.Order12Block{i}" for i in range(blocks))
cases=" ∨ ".join(f"b = {i}" for i in range(blocks))
pattern=" | ".join("rfl" for _ in range(blocks))
branches="\n".join(f"  · exact equality12_block{i}" for i in range(blocks))
p.write_text(imports+f"""
namespace Erdos580.GeneratedEquality
open Erdos580.Equality Erdos580.Target35Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem equality_layouts12 : LayoutTableOK (by decide : 0<12) es12 rs12 := by
  apply layout_table_of_blocks (by decide) es12 rs12 {chunk} (by decide) (by decide +kernel)
  intro b hb
  have hs : es12.size = {size} := by decide +kernel
  rw [hs] at hb
  have hcases : {cases} := by omega
  rcases hcases with {pattern}
{branches}
#print axioms equality_layouts12
end Erdos580.GeneratedEquality
""")
print(f"Generated {blocks} equality blocks, {size} rows")
