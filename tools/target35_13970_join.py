"""Assemble direct orbit rows with the previously checked cover theorems.

The generator proposes proof terms; Lean checks the references, the literal
orbit relation and the exhaustive prefix/suffix split. No certificate is
accepted on the basis of a Python count or a successful CI status alone.
"""
import argparse
import re
from pathlib import Path
from target35_13970_pair_search import rot, reflect, bits
from target35_13970_emit_orbits import subsets, ls

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--covers",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--full",action="store_true")
    args=p.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    table={}
    reps=[]
    for A in range(1<<17):
        if not 8<=A.bit_count()<=11 or A in table:
            continue
        reps.append(A)
        for flip in (False,True):
            X=reflect(A) if flip else A
            for z in range(17):
                table.setdefault(rot(X,z),(A,z,flip))
    assert len(table)==80444 and len(reps)==2492
    covers={}
    for src in args.covers.glob("Cover*.lean"):
        for n in re.findall(r"(?m)^theorem ref(\d+)_checked\s*:",src.read_text()):
            n=int(n)
            assert n not in covers,n
            covers[n]=src.stem
    assert set(covers)==set(reps)
    ps,qs,rs=map(subsets,(list(range(8)),list(range(8,12)),list(range(12,17))))
    right=ls(range(12,17))
    indices=range(len(ps)) if args.full else [ps.index(15),ps.index(255)]
    for i in indices:
        P=ps[i]
        js=range(len(qs)) if args.full else [0,qs.index(3<<8)]
        deps=set()
        lines=["namespace Erdos580.Target35Kernel","set_option maxRecDepth 50000","set_option maxHeartbeats 0"]
        for j in js:
            Q=qs[j]
            name=f"joined{i}_{j}"
            masks=f"((maskSubsets ({right} : List (Fin 17))).map (fun R => {ls(bits(P))} ++ {ls(bits(Q))} ++ R))"
            rows=[]
            proof=[]
            for R in rs:
                A=P|Q|R
                a,z,flip=table.get(A,(0,0,False))
                if A in table:
                    assert A==rot(reflect(a) if flip else a,z)
                    deps.add(covers[a])
                    n=f"ref{a}"
                    rows.append(f"({n}A,{z},{str(flip).lower()})")
                    proof.append(f"(fun _ _ => goodRef_of_checked_cover {n}A {n}Groups {n}Rules {n}_checked.1 {n}_checked.2)")
                else:
                    rows.append("([],0,false)")
                    literal=f"({ls(bits(A))} : List (Fin 17))"
                    proof.append(f"(fun hl hu => False.elim ((by decide +kernel : ¬ (8 ≤ {literal}.length ∧ {literal}.length ≤ 11)) ⟨hl,hu⟩))")
            term="True.intro"
            for h in reversed(proof):
                term=f"⟨{h},\n{term}⟩"
            lines += [
                f"def {name}Rows : List LocalOrbitRow17 := {ls(rows)}",
                f"theorem {name}_checked : checkLocalRows17 {masks} {name}Rows = true := by decide +kernel",
                f"theorem {name}_good : LocalRowsGood17 {masks} {name}Rows := by",
                f"  exact {term}",
                f"theorem {name}_exists : ∃ rows, checkLocalRows17 {masks} rows = true ∧ LocalRowsGood17 {masks} rows := by",
                f"  exact ⟨{name}Rows, {name}_checked, {name}_good⟩",
                f"#print axioms {name}_exists"]
        if args.full:
            prefix=ls(bits(P))
            lines += [
                f"theorem joinedPrefix{i} : ∀ Q ∈ maskSubsets ({ls(range(8,12))} : List (Fin 17)),",
                f"    ∃ rows, checkLocalRows17 ((maskSubsets ({right} : List (Fin 17))).map (fun R => {prefix} ++ Q ++ R)) rows = true ∧",
                f"      LocalRowsGood17 ((maskSubsets ({right} : List (Fin 17))).map (fun R => {prefix} ++ Q ++ R)) rows := by",
                f"  change ∀ Q ∈ ({ls(ls(bits(Q)) for Q in qs)} : List (List (Fin 17))), _",
                *[x for j in js for x in ("  apply forall_mem_cons17",f"  · exact joined{i}_{j}_exists")],
                "  simp",
                f"#print axioms joinedPrefix{i}"]
        lines += ["end Erdos580.Target35Kernel"]
        imports=["import Target35Kernel.JoinedOrbitAssembly"]+[f"import GeneratedCovers17.{n}" for n in sorted(deps)]
        (out/f"Prefix{i}.lean").write_text("\n".join(imports+lines)+"\n")
    if args.full:
        imports=[f"import GeneratedJoined17.Prefix{i}" for i in indices]
        lines=["namespace Erdos580.Target35Kernel","set_option maxRecDepth 100000","set_option maxHeartbeats 0",
            "theorem all_low_refs13970 : ∀ p : Fin 17 → Bool, 8 ≤ ((List.finRange 17).filter p).length →",
            "    ((List.finRange 17).filter p).length ≤ 11 → GoodRef17 ((List.finRange 17).filter p) := by",
            f"  apply all_low_refs_of_local_blocks17 {ls(range(8))} {ls(range(8,12))} {right} (by decide +kernel)",
            f"  change ∀ P ∈ ({ls(ls(bits(P)) for P in ps)} : List (List (Fin 17))), _"]
        for i in indices:
            lines += ["  apply forall_mem_cons17",f"  · exact joinedPrefix{i}"]
        lines += ["  simp","#print axioms all_low_refs13970","end Erdos580.Target35Kernel"]
        (out/"Assembly.lean").write_text("\n".join(imports+lines)+"\n")
    print("Generated joined proof terms for",len(indices),"prefixes; not verified yet")

if __name__=="__main__":
    main()
