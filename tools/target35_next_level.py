"""Create only the next transparent inventory, using the historical labeling.
No isomorphism or coverage claim is made by this generator."""
import argparse
from pathlib import Path
from target35_local_tree_pilot import trees, edges

p=argparse.ArgumentParser()
p.add_argument("--order",type=int,required=True)
args=p.parse_args()
n=args.order
assert 2<=n<=17
gs=trees(n)
chunks=[gs[i:i+128] for i in range(0,len(gs),128)]
defs="\n".join(f"def level{n}_{i} : TreeLevel := #["+",".join(map(edges,c))+"]" for i,c in enumerate(chunks))
concat=" ++ ".join(f"level{n}_{i}" for i in range(len(chunks)))
out=Path("GeneratedTrees")
out.mkdir(exist_ok=True)
(out/f"Level{n}.lean").write_text(
    "import Erdos580.TreeWitness\nnamespace Erdos580.GeneratedTrees\n"
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    +defs+f"\ndef level{n} : TreeLevel := "+concat+"\nend Erdos580.GeneratedTrees\n")
print(f"Generated {len(gs)} candidate representatives for order {n}")
