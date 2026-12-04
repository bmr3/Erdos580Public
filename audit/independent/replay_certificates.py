"""Independent trace replay: no import from the certificate generator.
Checks the refutation rules of Checker.lean using Python sets.
This does not check the graph meaning of each forbidden clause or run Lean.
Public snapshot adapter: archive located at repository root.
"""
import gzip, hashlib, itertools, json
from collections import Counter
from pathlib import Path

archive=Path(__file__).resolve().parents[2]/'certificates26.json.gz'
records=json.loads(gzip.decompress(archive.read_bytes()))
canonical=hashlib.sha256(json.dumps(records,sort_keys=True,separators=(',',':')).encode()).hexdigest()
assert canonical=='a52e208dfcc95aed0ad7bfd2f6e4a4775553263144f48235e123696defbc3bac'
assert [(r['i'],r['c']) for r in records]==list(itertools.product(range(1,15),range(8,14)))
edge_id={e:i for i,e in enumerate(itertools.combinations(range(13),2),1)}
counts=Counter()

def group_set(mask):
    assert isinstance(mask,int) and mask>=0
    return frozenset(i for i in range(mask.bit_length()) if mask & (1<<i))

for rec in records:
    i,c,m=rec['i'],rec['c'],rec['m']
    fixed={edge_id[tuple(sorted((x,(x+1)%c)))] for x in range(c)}
    U=frozenset(rec['U']); assert U==frozenset(range(1,79))-fixed
    clauses=[frozenset(cl) for cl in rec['C']]
    assert all(cl<=U for cl in clauses)
    clause_set=set(clauses)
    target=m-c
    local=Counter()
    def replay(node,S,P):
        assert S.isdisjoint(P) and S|P<=U
        assert node[0]=='u' and len(node)==3
        for v,j in node[1]:
            assert 0<=j<len(clauses)
            assert v in P and clauses[j]<=S|{v}
            P=P-{v}; local['drop']+=1
        op=node[2]; tag=op[0]; local[tag]+=1
        if tag=='f':
            assert len(op)==2 and 0<=op[1]<len(clauses)
            assert clauses[op[1]]<=S
        elif tag=='b':
            assert len(op)==2
            gs=[group_set(x) for x in op[1]]
            assert len(S)+len(gs)<target
            assert P<=frozenset().union(*gs)
            for g in gs:
                assert all(frozenset(pair) in clause_set for pair in itertools.combinations(g,2))
        elif tag=='s':
            assert len(op)==4 and op[1] in P
            v=op[1]; P=P-{v}
            replay(op[2],S|{v},P); replay(op[3],S,P)
        else: raise ValueError(tag)
    replay(rec['proof'],frozenset(),U)
    counts.update(local)
    print(f'PASS core={i:02d} c={c:02d} clauses={len(clauses)} rules={sum(local.values())}',flush=True)
print('SHA256',canonical)
assert sum(counts.values())==486111
print('PASS 84/84 independent refutation replay')
print('Rules:',dict(counts),'total',sum(counts.values()))
