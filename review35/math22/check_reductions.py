"""Independent numerical interpretation of Target35 Sections 2--6.
Uses only Python stdlib, no archived screening/block-cap code or positives.
Run with argument extracted receipts/final_clean_16Dec/base.
"""
import csv, json, sys
from collections import Counter, defaultdict, deque
from functools import lru_cache
from pathlib import Path

base=Path(sys.argv[1])
def tree(layout):
    depths=tuple(map(int,layout.split()))
    adj=[set() for _ in depths]; stack=[]
    for v,d in enumerate(depths):
        assert (v==0 and d==0) or (v>0 and 1<=d<=len(stack))
        stack=stack[:d]
        if d:
            w=stack[-1]; adj[v].add(w); adj[w].add(v)
        stack.append(v)
    return adj

def distances(adj,v):
    dist={v:0}; queue=deque([v])
    while queue:
        u=queue.popleft()
        for w in adj[u]:
            if w not in dist:dist[w]=dist[u]+1;queue.append(w)
    assert len(dist)==len(adj)
    return dist

def density_bounds(k, adj):
    deg=list(map(len,adj)); L={v for v,d in enumerate(deg) if d==1}
    F=set(range(k))-L; f=len(F)
    far=max(distances(adj,0).items(),key=lambda p:p[1])[0]
    diameter=max(distances(adj,far).values())
    branching=[v for v,d in enumerate(deg) if d>2]
    # Corollary 9 BLW: a path with additional leaves at ONE vertex.
    if diameter<=5:return 'diameter',[],F
    if len(branching)<=1 and all(len(adj[v]&F)<=2 for v in branching):
        return 'path-star',[],F
    assert f>=3 and max(len(adj[v]&F) for v in F)<f-1
    ell={v:len(adj[v]&L) for v in F}
    dist=distances(adj,0); parts=[{v for v in dist if dist[v]%2==j} for j in (0,1)]
    caps=[]; good=[]
    for P,Q in [parts,parts[::-1]]:
        X,Y=P&F,Q&F; a,b=len(X),len(Y)
        assert a and b
        p,q=len(P),b
        R=P|Y
        caps.append(peel(k,k,p,q))
        for Z,aa,bb in ((P,p,q),(Y,q,p)):
            if aa>=2 and bb>=2 and any(len(adj[v]&R)==1 for v in Z):
                # Closed-form maximum at the breakpoint in Lemma 3.2.
                caps.append(min(peel(k,k,aa,bb),max(peel(k,k,aa-1,bb),
                    (aa-1)*k+(k-aa)*(bb-1))))
        parents=[v for v in Y if ell[v]>0]
        if min(a,b)>=2 and len(parents)==1 and len(adj[parents[0]]&F)==1:
            D=a+ell[parents[0]]-1
            M=max(k*D,(k-a+1)*D+(a-1)*(k-a))
            caps.append(max(peel(k,k,a,b),M))
        D=a+sum(ell[v] for v in Y)
        good.append((a,b,D))
        reduced=sum(len(adj[v]&F)>1 for v in X)
        if reduced:good.append((reduced,b,D))
    lo=max(2*k+1,*( (k*k-W+1)//2 for W in caps))
    hi=(k*(f-2)-1)//2
    accepted=[]
    for m in range(lo,hi+1):
        E=k*k-2*m
        U=min(k-1,max(f-1+max(ell.values()),((k+1)*(f-2)+1)//2-m)-1)
        if E>k*U:continue
        for a,b,D in good:
            # Enumerate the actual necessary interval for each number of good
            # vertices; use upper bound on that count from total degree.
            ok=False
            if D>U:
                ok=E<=k*U
            else:
                for g in range(min(k,E//D)+1):
                    if E<=min(g*U,peel(k,g,a,b))+(k-g)*min(U,D-1):
                        ok=True; break
            if not ok:break
        else:accepted.append(m)
    return 'arithmetic',accepted,F

def peel(x,y,a,b):
    if x<a or y<b:return x*y
    return x*(b-1)+y*(a-1)-(a-1)*(b-1)

def choose2(n):return n*(n-1)//2

@lru_cache(None)
def block(n,c):
    if n<=c:return choose2(n)
    if c==3:return -10**9
    return max(choose2(c+1-a)+a*(n-c-1+a) for a in (2,c//2))

@lru_cache(None)
def budget(w,c):
    # Any block uses b-1 units; permit unused units for isolated vertices.
    if w==0:return 0
    return max([budget(w-1,c)]+[block(b,c)+budget(w-b+1,c) for b in range(2,w+2)])

files={14:'29/target41/target29.csv',15:'31/target31/rows.csv',16:'33/target33/rows.csv',17:'35/target35/rows.csv'}
expected={k:{(r['layout'],int(r['m'])) for r in csv.DictReader((base/p).open())} for k,p in files.items()}
actual=defaultdict(set); classes=defaultdict(Counter); info={}
for line in (base/'phase1/audit/all_tree_layouts.txt').open():
    k_s,layout=line.strip().split(' ',1);k=int(k_s)
    if k<14:continue
    g=tree(layout); kind,ms,F=density_bounds(k,g); classes[k][kind]+=1
    if ms:
        actual[k].update((layout,m) for m in ms)
        info[k,layout]=(len(F),max(len(g[v]&F) for v in F)<=2)
for k in files:
    assert actual[k]==expected[k],(k,len(actual[k]),len(expected[k]),list(actual[k]-expected[k])[:5],list(expected[k]-actual[k])[:5])
    print(k,'trees',sum(classes[k].values()),'classes',dict(classes[k]),'exact residual identities',len(actual[k]),flush=True)
seen=set(); count=Counter()
ledger14={}
for i,c,m,method in json.load((base/'phase5/elementary14.json').open()):
    key=(int(i),int(m),int(c));assert key not in ledger14 and method in ('block','path')
    ledger14[key]='Kopylov' if method=='block' else 'path in cycle'
for row in csv.DictReader((base/'alternative14.csv').open()):
    key=(int(row['index']),int(row['m']),int(row['c']));assert key not in ledger14;ledger14[key]='other'
for row in csv.DictReader((base/'profile_fresh_status_14.csv').open()):
    if row['status']=='alternative':continue
    key=(int(row['index']),int(row['m']),int(row['c']));assert key not in ledger14;ledger14[key]='other'
finals={14:files[14],15:'31/target31/closed_final.csv',16:'33/target33/closed_final.csv',17:'audit/resolved_full.csv'}
for k,source in finals.items():
    keys14=set()
    for row in csv.DictReader((base/source).open()):
        assert int(row['k'])==k
        m=int(row['m']);layout=row['layout']
        assert (layout,m) in actual[k] and (k,layout,m) not in seen;seen.add((k,layout,m))
        f,path=info[k,layout];assert f==int(row['core']) and path==bool(int(row['pathcore']))
        if k==14:
            i=int(row['index'])
            branches={str(c):ledger14[i,m,c] for c in range(3,k+1)}
            keys14.update((i,m,c) for c in range(3,k+1))
        else:branches=json.loads(row['branches'])
        assert set(map(int,branches))==set(range(3,k+1))
        for c0,route in branches.items():
            c=int(c0);count['all']+=1
            if route=='Kopylov':
                assert m>budget(k-1,c),(k,layout,m,c,budget(k-1,c))
                count['block']+=1
            elif route=='path in cycle':
                assert path and c>=f,(k,layout,m,c,f)
                count['path']+=1
            else:count['other']+=1
    if k==14:assert keys14==set(ledger14)
assert seen=={(k,layout,m) for k in actual for layout,m in actual[k]}
assert count=={'all':1211478,'block':610798,'path':63750,'other':536930},count
print('Complete branch keys; independently valid elementary exclusions:',dict(count),flush=True)
