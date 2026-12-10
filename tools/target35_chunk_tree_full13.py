"""Use original candidate isomorphisms, but prove target membership in
128-row chunks and lift it deductively to the unchanged global inventory."""
from pathlib import Path
import re
p=Path("GeneratedLocalTrees")
k=13
chunks=11
for i in range(1,551):
    path=p/f"Source{i}.lean"
    s=path.read_text().replace("import Target35Kernel.LocalTreeCoverage","import Target35Kernel.ChunkTreeMembership")
    def replace(m):
        j=int(m[1])
        target=m[2]
        block,jlocal=divmod(j,128)
        assert block<chunks
        graph=f"(pattern {k} {target})"
        proof=f"(level_member_of_lookup {k} level{k}_{block} ⟨{jlocal},by decide +kernel⟩ {target} (by decide +kernel))"
        prefix=lambda b:"("+" ++ ".join(f"level{k}_{q}" for q in range(b))+")"
        if block:
            proof=f"(level_member_append_right {k} {prefix(block)} level{k}_{block} {graph} {proof})"
        for q in range(block+1,chunks):
            proof=f"(level_member_append_left {k} {prefix(q)} level{k}_{q} {graph} {proof})"
        return "exact "+proof
    s,count=re.subn(r"exact level_member_of_lookup 13 level13 ⟨(\d+),by decide \+kernel⟩ (\w+) \(by decide \+kernel\)",replace,s)
    assert count>0
    path.write_text(s)
    if i % 64 == 0: print(f"Source{i}: replaced {count} global target lookups")

assert len(list(p.glob("Source*.lean")))==551
p.rename("GeneratedLocalTrees13")
