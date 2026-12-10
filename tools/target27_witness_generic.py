"""Generate complete local witnesses for the original selected case.
All rows are included once, in the original order. The original conclusion
will use the assembled proof by definitional equality, checked by Lean."""
import ast,re,sys
from pathlib import Path
ns=sys.argv[1]
assert re.fullmatch(r"Case_\d+_\d+",ns)
c=int(ns.rsplit("_",1)[1])
s=Path("Generated",ns+".lean").read_text()
def data(name):
    m=re.search(r"def "+name+r" : List \(List Nat\) := (\[\s*\n.*?\n\])",s,re.S)
    assert m,name
    return ast.literal_eval(m[1])
cs,rs=data("clauseData"),data("witnessData")
assert len(cs)==len(rs) and len(cs)>0
core=re.search(r"(?m)^def coreEdges : List \(Nat × Nat\) := (.*)$",s)[0]
fixed=re.search(r"(?m)^def fixedEdges : Finset Nat := (.*)$",s)[0]
p=Path("GeneratedWitnessFinal")
p.mkdir(exist_ok=True)
pre=f"""namespace {ns}
open Erdos580.Refutation Erdos580.GraphConnection Erdos580.Target35Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warningAsError true
"""
end=f"end {ns}\n"
(p/"Base.lean").write_text("import Target35Kernel.WitnessBlocks\n"+pre+core+"\n"+fixed+"\n"+end)
size=8
count=(len(cs)+size-1)//size
for i in range(count):
    a,b=cs[i*size:(i+1)*size],rs[i*size:(i+1)*size]
    (p/f"Part{i}.lean").write_text("import GeneratedWitnessFinal.Base\n"+pre+
      f"def raw{i} : List (List Nat) := {a}\ndef rows{i} : List (List Nat) := {b}\n"+
      f"theorem witness_part{i} : checkRows coreEdges {c} fixedEdges (numericSets raw{i}).toList rows{i} = true := by decide +kernel\n"+
      f"#print axioms witness_part{i}\n"+end)
lines=[f"import GeneratedWitnessFinal.Part{i}" for i in range(count)]+[pre]
# Balanced joins keep elaboration depth bounded and avoid repeated checks.
nodes=[(f"raw{i}",f"rows{i}",f"witness_part{i}") for i in range(count)]
j=0
while len(nodes)>1:
    nxt=[]
    for i in range(0,len(nodes),2):
        if i+1==len(nodes):
            nxt.append(nodes[i]);continue
        a,r,ha=nodes[i];b,t,hb=nodes[i+1]
        x,y,h=f"joinedRaw{j}",f"joinedRows{j}",f"joinedWitness{j}"
        lines += [f"def {x} : List (List Nat) := {a} ++ {b}",
                  f"def {y} : List (List Nat) := {r} ++ {t}",
                  f"theorem {h} : checkRows coreEdges {c} fixedEdges (numericSets {x}).toList {y} = true :=",
                  f"  checkRows_numeric_append coreEdges {c} fixedEdges {a} {b} {r} {t} {ha} {hb}"]
        nxt.append((x,y,h));j+=1
    nodes=nxt
a,r,h=nodes[0]
lines += [f"theorem witness_checked : checkRows coreEdges {c} fixedEdges (numericSets {a}).toList {r} = true := {h}",
          "#print axioms witness_checked",end]
(p/"All.lean").write_text("\n".join(lines))
(p/"count.txt").write_text(str(count)+"\n")
(p/"pilot.txt").write_text("\n".join(map(str,sorted({0,count//2,count-1})))+"\n")
print(f"Generated {len(cs)} original witnesses in {count} blocks")
