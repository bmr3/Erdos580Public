"""Generate explicit clique-cover proof inputs for 13970.
The Python search is untrusted; Lean independently checks every map and cover.
Pilot covers one mask per degree 8 through 11.
"""
import argparse
import itertools as it
from pathlib import Path
from target35_13970_pair_search import generate, upward, forbidden_graph, color_partition, rot, bits, reflect

def ls(xs):
    return "[" + ",".join(map(str,xs)) + "]"

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--full",action="store_true")
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    records=generate()
    bad={h:upward(rows) for h,rows in records.items()}
    if args.full:
        seen=set()
        masks=[]
        for A in range(1<<17):
            if not 8<=A.bit_count()<=11 or A in seen:
                continue
            masks.append(A)
            seen.update(rot(X,j) for X in (A,reflect(A)) for j in range(17))
        assert len(masks)==2492
    else:
        masks=[(1<<d)-1 for d in range(8,12)]
    args.out.mkdir(parents=True,exist_ok=True)
    names=[]
    for start in range(0,len(masks),16):
        lines=["import Target35Kernel.Foundations",
               "namespace Erdos580.Target35Kernel",
               "set_option maxRecDepth 100000",
               "set_option maxHeartbeats 0"]
        for A in masks[start:start+16]:
            groups=color_partition(forbidden_graph(A,bad))
            d=A.bit_count()
            assert len(groups)<=15-d
            rules=[]
            for group in groups:
                for a,b in it.combinations(group,2):
                    i,h=a,(b-a)%17
                    if h>8:
                        i,h=b,(a-b)%17
                    X=rot(A,(17-i)%17)
                    req=next(r for r in records[h] if r&X==r)
                    t,positions=records[h][req]
                    kind={0:".zero",11:".eleven",15:".fifteen"}[t]
                    rules.append(f"⟨{i},{h},⟨{kind},{ls(positions)},{ls(bits(req))}⟩⟩")
            n=f"ref{A}"
            lines += [
                f"def {n}A : List (Fin 17) := {ls(bits(A))}",
                f"def {n}Groups : List (List (Fin 17)) := {ls(ls(g) for g in groups)}",
                f"def {n}Rules : List ShiftedRule17 := {ls(rules)}",
                f"theorem {n}_checked : checkCover17 {n}A {n}Groups {n}Rules = true ∧ {n}A.length + {n}Groups.length ≤ 15 := by decide +kernel",
                f"#print axioms {n}_checked",
                f"theorem {n}_bound {{V : Type}} (H : HamiltonHost17 V) (s t : V) (q : Fin 17 → Bool)",
                "    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t)",
                f"    (hA : ∀ a ∈ {n}A, H.adj s (H.lab a))",
                "    (hq : ∀ a, q a = true → H.adj t (H.lab a)) :",
                f"    ((List.finRange 17).filter q).length ≤ {15-d} := by",
                f"  exact Nat.le_trans (checked_cover17_sound H s t {n}A {n}Groups {n}Rules q {n}_checked.1 hst hs ht hA hq) (by decide +kernel)",
                f"#print axioms {n}_bound"]
            names += [n+"_checked",n+"_bound"]
        lines += ["end Erdos580.Target35Kernel"]
        (args.out/f"Cover{start//16}.lean").write_text("\n".join(lines)+"\n")
    (args.out/"expected.txt").write_text("\n".join(names)+"\n")
    print(f"Generated {len(masks)} explicit cover certificates (not yet verified)")
if __name__=="__main__":
    main()
