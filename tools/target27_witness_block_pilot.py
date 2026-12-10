"""Check three literal blocks of the actual Case_7_8 graph witnesses.
No full certificate conclusion is asserted by this pilot."""
import ast,re
from pathlib import Path
s=Path("Generated/Case_7_8.lean").read_text()
def data(name):
    m=re.search(r"def "+name+r" : List \(List Nat\) := (\[\s*\n.*?\n\])",s,re.S)
    assert m,name
    return ast.literal_eval(m[1])
cs,rs=data("clauseData"),data("witnessData")
assert len(cs)==len(rs) and len(cs)>16
core=re.search(r"(?m)^def coreEdges : List \(Nat × Nat\) := (.*)$",s)[1]
fixed=re.search(r"(?m)^def fixedEdges : Finset Nat := (.*)$",s)[1]
c=8
p=Path("GeneratedWitnessPilot")
p.mkdir(exist_ok=True)
for j,i in enumerate((0,len(cs)//2,len(cs)-8)):
    lines=f"""import Target35Kernel.WitnessBlocks
namespace Erdos580.Target35Kernel.WitnessPilot{j}
open Erdos580.Refutation Erdos580.GraphConnection
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def core : List (Nat × Nat) := {core}
def fixed : Finset Nat := {fixed}
def cs : List (List Nat) := {cs[i:i+8]}
def rs : List (List Nat) := {rs[i:i+8]}
theorem witness_block : checkRows core {c} fixed (numericSets cs).toList rs = true := by decide +kernel
#print axioms witness_block
end Erdos580.Target35Kernel.WitnessPilot{j}
"""
    (p/f"Block{j}.lean").write_text(lines)
print(f"Generated 24 actual witness rows out of {len(cs)}; full witness check not claimed")
