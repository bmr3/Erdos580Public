"""Generate direct literal rows. Never use kernel evaluation of a global array.
The local row checker verifies the actual orbit relation, independently of Python.
"""
import argparse
from pathlib import Path
from target35_13970_pair_search import rot, reflect, bits
from target35_13970_emit_orbits import subsets, ls

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--full",action="store_true")
    args=p.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    table={}
    for A in range(1<<17):
        if not 8<=A.bit_count()<=11 or A in table:
            continue
        for flip in (False,True):
            X=reflect(A) if flip else A
            for z in range(17):
                table.setdefault(rot(X,z),(A,z,flip))
    assert len(table)==80444
    left,middle,right=list(range(8)),list(range(8,12)),list(range(12,17))
    ps,qs,rs=map(subsets,(left,middle,right))
    choices=[(i,j) for i in range(len(ps)) for j in range(len(qs))] if args.full else [(ps.index(15),qs.index(3<<8)),(ps.index(85),qs.index(5<<8)),(ps.index(255),qs.index(0)),(ps.index(0),qs.index(15<<8))]
    total=0
    for i,j in choices:
        P,Q=ps[i],qs[j]
        name=f"localOrbit{i}_{j}"
        masks=f"((maskSubsets ({ls(right)} : List (Fin 17))).map (fun R => {ls(bits(P))} ++ {ls(bits(Q))} ++ R))"
        rows=[]
        for R in rs:
            A=P|Q|R
            a,z,flip=table.get(A,(0,0,False))
            if A in table:
                assert A==rot(reflect(a) if flip else a,z)
                total+=1
            rows.append(f"({ls(bits(a))},{z},{str(flip).lower()})")
        lines=["import Target35Kernel.LocalOrbitCoverage","namespace Erdos580.Target35Kernel",
               "set_option maxRecDepth 20000","set_option maxHeartbeats 0",
               f"def {name}Rows : List LocalOrbitRow17 := {ls(rows)}",
               f"theorem {name}_checked : checkLocalRows17 {masks} {name}Rows = true := by decide +kernel",
               f"#print axioms {name}_checked",
               f"theorem {name}_sound (hg : LocalRowsGood17 {masks} {name}Rows) :",
               f"    ∀ A ∈ {masks}, 8 ≤ A.length → A.length ≤ 11 → GoodRef17 A := by",
               f"  exact local_rows_sound17 _ _ {name}_checked hg",
               f"#print axioms {name}_sound","end Erdos580.Target35Kernel"]
        (out/f"Block{i}_{j}.lean").write_text("\n".join(lines)+"\n")
    if args.full:
        assert total==80444
    print(f"Generated {len(choices)} local blocks, {len(choices)*len(rs)} rows, {total} relevant masks")
if __name__=="__main__":
    main()
