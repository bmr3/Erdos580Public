"""Independent check of graph semantics of each clause used in the regenerated proofs.
Uses explicit injective tree embeddings or simple cycles, no NetworkX or generator import.
Public snapshot adapter: archive located at repository root.
"""
import gzip,json,itertools as I
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
N=13
PAIRS=list(I.combinations(range(N),2))
ID={e:i+1 for i,e in enumerate(PAIRS)}

def used(rec):
    C=rec['C']; pairs={tuple(x):j for j,x in enumerate(C) if len(x)==2}
    result=set(); stack=[rec['proof']]
    while stack:
        _,d,node=stack.pop(); result.update(j for _,j in d)
        if node[0]=='f':result.add(node[1])
        elif node[0]=='b':
            for mask in node[1]:result.update(pairs[p] for p in I.combinations([i for i in range(mask.bit_length()) if mask>>i&1],2))
        elif node[0]=='s':stack.extend(node[2:])
        else:raise ValueError(node[0])
    return sorted(result)

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b

def solve_case(rec):
    c=rec['c']; tree={u:set() for e in rec['F'] for u in e}
    for u,v in rec['F']:tree[u].add(v);tree[v].add(u)
    assert len(tree)==9 and len(rec['F'])==8
    root=max(tree,key=lambda u:len(tree[u])); order=[root];parent={root:None}
    for u in order:
        for v in sorted(tree[u],key=lambda v:-len(tree[v])):
            if v not in parent:parent[v]=u;order.append(v)
    assert len(order)==9
    fixed={ID[tuple(sorted((i,(i+1)%c)))] for i in range(c)}
    counts=Counter(); witnesses=[]
    for j in used(rec):
        edges=fixed|set(rec['C'][j]); A=[0]*N
        for e in edges:
            u,v=PAIRS[e-1]; A[u]|=1<<v; A[v]|=1<<u
        deg=[x.bit_count() for x in A]; mp={}
        def embed(i,used_mask):
            if i==len(order):return dict(mp)
            u=order[i]; p=parent[u]; cand=((1<<N)-1 if p is None else A[mp[p]])&~used_mask
            for v in bits(cand):
                if deg[v]<len(tree[u]):continue
                if (A[v]&~used_mask).bit_count()<len(tree[u])-(p is not None):continue
                mp[u]=v
                r=embed(i+1,used_mask|(1<<v))
                if r is not None:return r
            mp.pop(u,None)
            return None
        emb=embed(0,0)
        if emb is not None:
            assert len(set(emb.values()))==len(tree)
            assert all(ID[tuple(sorted((emb[u],emb[v])))] in edges for u,v in rec['F'])
            counts['tree']+=1; witnesses.append([j,'tree',sorted(emb.items())]);continue
        def cycle(start,path,seen):
            u=path[-1]
            if len(path)>c and A[u]>>start&1:return list(path)
            cand=A[u]&~seen&~((1<<(start+1))-1)
            for v in bits(cand):
                r=cycle(start,path+[v],seen|(1<<v))
                if r is not None:return r
            return None
        ring=None
        for u in range(N-c):
            ring=cycle(u,[u],1<<u)
            if ring is not None:break
        assert ring is not None,(rec['i'],c,j)
        assert len(ring)>c and len(set(ring))==len(ring)
        assert all(ID[tuple(sorted((u,v)))] in edges for u,v in zip(ring,ring[1:]+ring[:1]))
        counts['cycle']+=1; witnesses.append([j,'cycle',ring])
    return rec['i'],c,dict(counts),witnesses

if __name__=='__main__':
    records=json.loads(gzip.decompress((Path(__file__).resolve().parents[2]/'certificates26.json.gz').read_bytes()))
    total=Counter(); allw=[]
    with ProcessPoolExecutor(max_workers=5) as pool:
        for i,c,counts,w in pool.map(solve_case,records):
            print(f'PASS core={i:02d} c={c:02d} {counts}',flush=True);total.update(counts);allw.append({'i':i,'c':c,'witnesses':w})
    assert len(allw)==84
    assert sum(total.values())==18915
    Path(__file__).with_name('independent_graph_witnesses.json.gz').write_bytes(gzip.compress(json.dumps(allw,separators=(',',':')).encode(),mtime=0))
    print('PASS 84/84 graph cases; used clause witnesses',dict(total),'total',sum(total.values()))
