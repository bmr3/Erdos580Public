"""Split the order-12 attachment closure into independently checked pieces.
The final theorem still has the original levelClosureOK statement.
The number of representatives is checked by Lean, not assumed.
"""
from pathlib import Path
import networkx as nx

n=11
chunk=4
size=sum(1 for _ in nx.nonisomorphic_trees(n))
blocks=(size+chunk-1)//chunk
p=Path("GeneratedTrees/Closure11.lean")
s=p.read_text()
marker="theorem closure11 :"
assert s.count(marker)==1
head,tail=s.split(marker)
header, data=head.split("namespace Erdos580.GeneratedTrees\n",1)
header += "import Target35Kernel.TreeCoverage\n"
Path("GeneratedTrees/Closure11Data.lean").write_text(header+"namespace Erdos580.GeneratedTrees\n"+data+"end Erdos580.GeneratedTrees\n")
for i in range(blocks):
    text=f"""import GeneratedTrees.Closure11Data
namespace Erdos580.GeneratedTrees
open Erdos580.Target35Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem closure11_block{i} :
    checkAttachmentBlock 11 level11 level12 rows11 ({i}*{chunk})
      (min {chunk} (level11.size-{i}*{chunk})) = true := by
  decide +kernel
#print axioms closure11_block{i}
end Erdos580.GeneratedTrees
"""
    Path(f"GeneratedTrees/Closure11Block{i}.lean").write_text(text)
imports="\n".join(f"import GeneratedTrees.Closure11Block{i}" for i in range(blocks))
cases=" ∨ ".join(f"b = {i}" for i in range(blocks))
branches="\n".join(f"  · exact closure11_block{i}" for i in range(blocks))
pattern=" | ".join("rfl" for _ in range(blocks))
p.write_text(imports+f"""
namespace Erdos580.GeneratedTrees
open Erdos580.Target35Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem closure11 : levelClosureOK 11 level11 level12 rows11 := by
  apply levelClosure_of_blocks 11 level11 level12 rows11 {chunk} (by decide) (by decide +kernel)
  intro b hb
  have hs : level11.size = {size} := by decide +kernel
  rw [hs] at hb
  have hcases : {cases} := by omega
  rcases hcases with {pattern}
{branches}
#print axioms closure11
end Erdos580.GeneratedTrees
""")
print(f"Generated {blocks} attachment blocks of at most {chunk} representatives")
