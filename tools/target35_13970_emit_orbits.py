"""Emit the complete mask-to-representative map as untrusted Lean inputs.

Each block follows the exact recursive order of maskSubsets in Foundations.
A separate theorem must establish the goodness of every referenced representative.
No mathematical claim relies on the Python enumeration count.
"""
import argparse
from pathlib import Path
from target35_13970_pair_search import rot, reflect, bits

def subsets(xs):
    if not xs:
        return [0]
    tail = subsets(xs[1:])
    return tail + [a | (1 << xs[0]) for a in tail]

def ls(xs):
    return "[" + ",".join(map(str,xs)) + "]"

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--full",action="store_true")
    args=p.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    reps=[]
    table={}
    for A in range(1<<17):
        if not 8<=A.bit_count()<=11 or A in table:
            continue
        i=len(reps)
        reps.append(A)
        for flip in (False,True):
            X=reflect(A) if flip else A
            for z in range(17):
                table.setdefault(rot(X,z),(i,z,flip))
    assert len(reps)==2492 and len(table)==80444
    for A,(i,z,flip) in table.items():
        assert A == rot(reflect(reps[i]) if flip else reps[i],z)
    header="import Target35Kernel.MaskCoverage\nnamespace Erdos580.Target35Kernel\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    chunks=[]
    for start in range(0,len(reps),128):
        name=f"orbitRepsChunk{start//128}"
        chunks.append((name,f"def {name} : Array (List (Fin 17)) := #"+ls(ls(bits(a)) for a in reps[start:start+128])))
    (out/"Reps.lean").write_text(header+"\n".join(src for _,src in chunks)+"\ndef orbitReps : Array (List (Fin 17)) := "+" ++ ".join(n for n,_ in chunks)+"\nend Erdos580.Target35Kernel\n")
    left=list(range(8))
    right=list(range(8,17))
    prefixes=subsets(left)
    suffixes=subsets(right)
    indices=range(len(prefixes)) if args.full else [prefixes.index(15),prefixes.index(85)]
    total=0
    for j in indices:
        P=prefixes[j]
        rows=[]
        for Q in suffixes:
            A=P|Q
            i,z,flip=table.get(A,(0,0,False))
            rows.append(f"({i},{z},{str(flip).lower()})")
            total+=int(A in table)
        # Row data are deliberately split into moderate syntax nodes.
        name=f"orbitBlock{j}"
        lines=["import GeneratedOrbits17.Reps",
               "namespace Erdos580.Target35Kernel",
               "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
               f"def {name}Prefix : List (Fin 17) := {ls(bits(P))}"]
        parts=[]
        for start in range(0,len(rows),64):
            part=f"{name}Rows{start//64}"
            parts.append(part)
            lines.append(f"def {part} : List OrbitRow17 := {ls(rows[start:start+64])}")
        lines += [
            f"def {name}Rows : List OrbitRow17 := "+" ++ ".join(parts),
            f"theorem {name}_checked : checkOrbitRows17 orbitReps ((maskSubsets ({ls(right)} : List (Fin 17))).map (fun Q => {name}Prefix ++ Q)) {name}Rows = true := by",
            "  decide +kernel",
            f"#print axioms {name}_checked",
            f"theorem {name}_sound (hrep : ∀ (i : Nat) (R : List (Fin 17)), orbitReps[i]? = some R → GoodRef17 R) :",
            f"    ∀ A ∈ (maskSubsets ({ls(right)} : List (Fin 17))).map (fun Q => {name}Prefix ++ Q),",
            "      8 ≤ A.length → A.length ≤ 11 → GoodRef17 A := by",
            f"  exact orbit_rows_sound17 orbitReps _ {name}Rows hrep {name}_checked",
            f"#print axioms {name}_sound",
            "end Erdos580.Target35Kernel"]
        (out/f"Block{j}.lean").write_text("\n".join(lines)+"\n")
    if args.full:
        assert total==80444
    print(f"Generated {len(indices)} blocks, {len(indices)*len(suffixes)} rows, {total} relevant masks")

if __name__=="__main__":
    main()
