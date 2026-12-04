"""Regenerate the exact 84 archived proof traces; require matching SHA-256."""
import itertools as I, networkx as nx, gzip, json, hashlib
CORES=[
(42,[[0,7],[1,0],[1,2],[2,3],[3,4],[7,8],[8,9],[8,11]]),
(42,[[0,7],[1,0],[1,2],[2,3],[3,4],[7,8],[7,11],[8,9]]),
(42,[[0,7],[0,11],[1,0],[1,2],[2,3],[3,4],[7,8],[8,9]]),
(42,[[0,6],[0,10],[1,0],[1,2],[2,3],[6,7],[7,8],[10,11]]),
(45,[[0,9],[1,0],[1,2],[1,7],[2,3],[2,5],[9,10],[10,11]]),
(45,[[0,7],[1,0],[1,2],[2,3],[2,5],[7,8],[7,11],[8,9]]),
(42,[[0,7],[0,10],[1,0],[1,2],[2,3],[2,5],[7,8],[10,11]]),
(45,[[0,9],[1,0],[1,2],[1,6],[2,3],[6,7],[9,10],[10,11]]),
(42,[[0,9],[1,0],[1,2],[1,5],[1,7],[2,3],[9,10],[10,11]]),
(42,[[0,7],[1,0],[1,2],[1,5],[2,3],[7,8],[7,11],[8,9]]),
(45,[[0,7],[0,11],[1,0],[1,2],[1,5],[2,3],[7,8],[8,9]]),
(45,[[0,7],[0,10],[1,0],[1,2],[1,5],[2,3],[7,8],[10,11]]),
(45,[[0,5],[0,10],[1,0],[1,2],[2,3],[5,6],[5,8],[10,11]]),
(42,[[0,5],[0,8],[0,11],[1,0],[1,2],[2,3],[5,6],[8,9]])]
N=13
ID={e:i+1 for i,e in enumerate(I.combinations(range(N),2))}
def edge(u,v):return tuple(sorted((u,v)))
def forbidden_sets(F,c):
    cyc={edge(i,(i+1)%c) for i in range(c)}
    E=list(F.edges);forbidden=set()
    for u,v in I.combinations(F,2):
        path=nx.shortest_path(F,u,v)
        if len(path)<5 or len(path)>c:continue
        rest=[w for w in F if w not in path]
        for i in range(c):
            for d in (1,-1):
                mp=dict(zip(path,[(i+d*j)%c for j in range(len(path))]))
                avail=set(range(N))-set(mp.values())
                for other in I.permutations(sorted(avail),len(rest)):
                    mp.update(zip(rest,other))
                    forbidden.add(tuple(sorted(ID[edge(mp[a],mp[b])] for a,b in E if edge(mp[a],mp[b]) not in cyc)))
    for r in range(1,N-c+1):
        for mids in I.permutations(range(c,N),r):
            for i,j in I.combinations(range(c),2):
                if min(j-i,c-j+i)<r+1:
                    pth=(i,)+mids+(j,)
                    forbidden.add(tuple(sorted(ID[edge(a,b)] for a,b in zip(pth,pth[1:]))))
    reduced=set()
    for cl in sorted(forbidden,key=lambda x:(len(x),x)):
        if not any(sub in reduced for q in range(len(cl)) for sub in I.combinations(cl,q)):
            reduced.add(cl)
    return {ID[e] for e in cyc},reduced
def bits(xs):return sum(1<<x for x in xs)
def elems(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b
def prove(universe,clauses,target):
    U=bits(universe);C=[bits(c) for c in clauses]
    adj={v:U^(1<<v) for v in universe};at={v:[] for v in universe}
    for i,h in enumerate(C):
        vs=list(elems(h))
        for v in vs:at[v].append(i)
        if len(vs)==2:
            u,v=vs;adj[u]&=~(1<<v);adj[v]&=~(1<<u)
    def color(P):
        out=[]
        while P:
            Q=P;g=0
            while Q:
                b=Q&-Q;v=b.bit_length()-1;P^=b;Q^=b;Q&=~adj[v];g|=b
            out.append(g)
        return out
    def go(P,S,units):
        deleted=[]
        for i in units:
            h=C[i];r=h&~S
            if not r:return ['u',deleted,['f',i]]
            if r&(r-1)==0 and r&P:
                v=r.bit_length()-1;P^=r;deleted.append([v,i])
        if S.bit_count()>=target:raise ValueError('feasible instance')
        gs=color(P)
        if S.bit_count()+len(gs)<target:return ['u',deleted,['b',gs]]
        v=next(reversed(list(elems(gs[-1]))));b=1<<v
        return ['u',deleted,['s',v,go(P^b,S|b,at[v]),go(P^b,S,[])]]
    return go(U,0,[i for i,h in enumerate(C) if h.bit_count()<=1])
def main():
    records=[]
    for i,(m,F) in enumerate(CORES,1):
        for c in range(8,14):
            fixed,clauses=forbidden_sets(nx.Graph(F),c)
            U=sorted(set(ID.values())-fixed);C=sorted(clauses)
            records.append(dict(i=i,c=c,m=m,F=F,U=U,C=C,proof=prove(U,C,m-c)))
        print('Generated core',i,flush=True)
    h=hashlib.sha256(json.dumps(records,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    print('Canonical JSON SHA256',h)
    if h!='a52e208dfcc95aed0ad7bfd2f6e4a4775553263144f48235e123696defbc3bac':
        raise ValueError('original bundle mismatch')
    with gzip.open('../certificates26.json.gz','wt') as f:json.dump(records,f,separators=(',',':'))
if __name__=='__main__':main()
