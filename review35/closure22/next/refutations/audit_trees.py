"""Independent local certificate semantics check, with no imports from
original proof checkers. Clause validity is a separate obligation discharged
by the witness/premise replay; this checks the entire split/leaf inference
given those forbidden clauses. It reads proof inputs, not result archives.
"""
import argparse,ast,collections,concurrent.futures,csv,gzip,itertools,json,pathlib,sys,time
assert not sys.flags.optimize
p=argparse.ArgumentParser();p.add_argument("B",type=pathlib.Path);p.add_argument("out",type=pathlib.Path);p.add_argument("--workers",type=int,default=5);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
K=17;ROOT=a.B/"35/target35"
GEOM=ast.literal_eval((a.B/"phase5/geom17_cpp.h").read_text().split("=",1)[1].strip().rstrip(";").replace("{","[").replace("}","]"))
layouts={};expected={}
routes={"round4 combined checked hypergraph":"combined","round4 geometric checked hypergraph":"geom","round5-fast":"fast","round5-mixed":"mixed","round5-sym":"sym","round5-lastsmall":"lastsmall"}
for r in csv.DictReader((a.B/"audit/resolved_full.csv").open()):
    i,m=int(r["index"]),int(r["m"]);lay=tuple(map(int,r["layout"].split()));assert layouts.setdefault(i,lay)==lay
    for c,route in json.loads(r["branches"]).items():
        if route in routes:
            key=i,m,int(c);assert key not in expected;expected[key]=routes[route]
assert len(expected)==153
def bits(x):
    assert x>=0
    while x:
        y=x&-x;x^=y;yield y.bit_length()-1
def tree(i):
    adj=[set() for _ in range(K)];stack=[];lay=layouts[i];assert len(lay)==K
    for v,d in enumerate(lay):
        assert (v==d==0) or 1<=d<=len(stack);stack=stack[:d]
        if v:adj[v].add(stack[-1]);adj[stack[-1]].add(v)
        stack.append(v)
    keep=[v for v in range(K) if len(adj[v])>1]
    f=tuple(sum(1<<j for j,w in enumerate(keep) if w in adj[v]) for v in keep)
    mark=sum(1<<j for j,v in enumerate(keep) if adj[v]-set(keep))
    return f,mark
def iso_code(f,mark=0):
    n=len(f);assert all(0<=x<1<<n and not(x>>i&1) for i,x in enumerate(f))
    assert all((f[i]>>j&1)==(f[j]>>i&1) for i in range(n) for j in range(n))
    assert sum(x.bit_count() for x in f)==2*(n-1)
    def visit(v,parent):
        return (mark>>v&1,tuple(sorted(visit(w,v) for w in bits(f[v]) if w!=parent)))
    return min(visit(v,-1) for v in range(n))
def check(task):
    kind,row=task;i,m,c=row[:3];assert expected[i,m,c]==kind
    t0=time.monotonic()
    real,realmark=tree(i)
    cycle={tuple(sorted((v,(v+1)%c))) for v in range(c)}
    es=[e for e in itertools.combinations(range(K),2) if e not in cycle];n=len(es);goal=m-c
    if kind=="combined":
        _,_,_,nn,gg,clauses,nodes,proof=row;assert (nn,gg)==(n,goal);f=real;mark=0
    else:
        _,_,_,f,clauses,nodes,proof,*rest=row;f=tuple(f)
        assert iso_code(f)==iso_code(real)
        mark=rest[0] if rest else 0
        if kind=="lastsmall":
            assert len(rest)==1 and iso_code(f,mark)==iso_code(real,realmark) and (i,c,m) in ((1959,10,60),(1959,10,61))
        else:assert not rest
    assert nodes>0
    on=0;cf=[0]*n;trip=[[] for _ in range(n)];quad=[{} for _ in range(n)]
    assert len(set(clauses))==len(clauses)
    # Each reason has exactly two candidate edges left after its other
    # members become selected. Index the reasons by these selected members.
    for reason in clauses:
        assert isinstance(reason,int) and 0<reason<1<<n
        vs=list(bits(reason));l=len(vs);assert 1<=l<=(3 if kind in ("combined","geom") else 4)
        if l==1:on|=reason
        elif l==2:
            u,v=vs;cf[u]|=1<<v;cf[v]|=1<<u
        elif l==3:
            for v in vs:trip[v].append(reason^(1<<v))
        else:
            for u,v in itertools.combinations(vs,2):
                left=reason^(1<<u)^(1<<v)
                quad[u].setdefault(v,[]).append(left);quad[v].setdefault(u,[]).append(left)
    inc=[0]*K;cat=[0]*3
    for j,(u,v) in enumerate(es):
        b=1<<j;inc[u]|=b;inc[v]|=b;cat[0 if v<c else 1 if u<c else 2]|=b
    union=[sum(cat[j] for j in range(3) if s>>j&1) for s in range(1,8)]
    chord=[inc[v]&cat[0] for v in range(K)];cross=[inc[v]&cat[1] for v in range(K)]
    ff=len(f);q=K-c
    # Triple coordinates count optional chords, crossing edges, exterior edges.
    triples=[]
    for y in range(q*(c//2)+1):
        for z in range(q*(q-1)//2+1):
            x=m-y-z
            if c<=x<=min(c*(c-1)//2,GEOM[c][y][z]) and (c<ff or 2*x<=c*(ff-2)) and (q<ff or 2*z<=q*(ff-2)):
                if kind=="lastsmall" and y<4:continue
                triples.append((x-c,y,z))
    minimum=max(0,m-(K-1)*(ff-2)//2)
    # Precompute the subset/category sums for the geometry leaves.
    sums=[(t,tuple(sum(t[j] for j in range(3) if s>>j&1) for s in range(1,8))) for t in triples]
    counter=collections.Counter()
    todo=[(((1<<n)-1)^on,0,proof,cf)];visited=0
    while todo:
        P,A,node,conf=todo.pop();visited+=1
        assert not P&A
        typ=node[0];counter[typ]+=1
        if typ=="s":
            assert len(node)==4
            v=node[1];assert 0<=v<n and P>>v&1
            Q=P^(1<<v);take=Q&~conf[v]
            # Conflicts are persistent implications. A newly selected edge
            # activates precisely those reasons needing it and zero/one
            # previously selected companions. Keep only pairs still available.
            new=conf.copy()
            for rem in itertools.chain(trip[v],*(quad[v].get(u,()) for u in bits(A))):
                if rem&take==rem:
                    b=rem&-rem;d=rem^b
                    new[b.bit_length()-1]|=d;new[d.bit_length()-1]|=b
            todo.append((Q,A,node[3],conf));todo.append((take,A|(1<<v),node[2],new))
            continue
        if typ in ("e","c"):
            assert len(node)==2;mp=node[1];assert len(set(mp))==len(mp) and all(0<=x<K for x in mp)
            H=cycle|{es[j] for j in bits(A)}
            if typ=="e":assert len(mp)==ff and all(tuple(sorted((mp[u],mp[v]))) in H for u in range(ff) for v in bits(f[u]) if u<v)
            else:assert len(mp)>c and all(tuple(sorted((u,v))) in H for u,v in zip(mp,mp[1:]+mp[:1]))
            continue
        assert typ in ("b","g","y","h","j"),typ
        assert typ in (("b",) if kind=="combined" else ("b","g","y","h","j") if kind=="lastsmall" else ("b","g","y") if kind=="sym" else ("b","g"))
        groups=node[1];cover=0
        for g in groups:
            assert g>0 and g&P==g and not g&cover;cover|=g
            # Every two distinct available edges in the group have a reason
            # forbidding their joint selection under the current prefix.
            for v in bits(g):assert (g^(1<<v))&~conf[v]==0
        assert cover==P
        taken=A.bit_count()
        def upper(mask):return (A&mask).bit_count()+sum(bool(g&mask) for g in groups)
        if typ=="b":
            assert taken+len(groups)<goal;continue
        if typ=="g":
            if any(upper(inc[v])+(2 if v<c else 0)<minimum for v in range(K)):continue
            lo=tuple((A&mask).bit_count() for mask in cat);hi=tuple(upper(mask) for mask in union)
            assert not any(all(t[j]>=lo[j] for j in range(3)) and all(u<=v for u,v in zip(ts,hi)) for t,ts in sums)
            continue
        if typ=="y":
            hi0=upper(chord[0]);bad=False
            cs=0
            for v in range(c):
                cap=min(upper(chord[v]),hi0);bad|=(A&chord[v]).bit_count()>cap;cs+=cap
            cr=0;cap=K
            for v in range(c,K):
                cap=min(cap,upper(cross[v]));bad|=(A&cross[v]).bit_count()>cap;cr+=cap
            lo=tuple((A&mask).bit_count() for mask in cat);z=upper(cat[2])
            assert bad or not any(all(t[j]>=lo[j] for j in range(3)) and t[0]<=cs//2 and t[1]<=cr and t[2]<=z for t in triples)
            continue
        assert kind=="lastsmall" and len(node)==3
        mp=node[2];assert len(mp)==ff and all(-1<=v<K for v in mp)
        hv=[v for v in mp if v>=0];assert len(hv)==len(set(hv))
        low=[v for v in range(ff) if mp[v]<0];assert low
        H=cycle|{es[j] for j in bits(A)}
        assert all(not(mark>>v&1) and all(mp[w]>=0 for w in bits(f[v])) for v in low)
        assert all(tuple(sorted((mp[u],mp[v]))) in H for u in range(ff) if mp[u]>=0 for v in bits(f[u]) if u<v and mp[v]>=0)
        left=goal-taken
        if left<0:continue # no exact-density completion exists
        ds=[sum(v in e for e in H)+min(left,sum(bool(g&inc[v]) for g in groups)) for v in range(K)]
        if typ=="h":
            lower=sorted(K-sum(ds[mp[w]] for w in bits(f[v])) for v in low)
            assert all(b>=j+1 for j,b in enumerate(lower));continue
        assert typ=="j" and len(low)==1 and f[low[0]].bit_count()==2
        # Refine the high degrees using the same orbit-wide ordering bounds.
        ch0=upper(chord[0])
        for v in range(c):
            ds[v]=min(ds[v],2+min(ch0,upper(chord[v]))+((P|A)&cross[v]).bit_count())
        cap=K
        for v in range(c,K):
            cap=min(cap,upper(cross[v]));ds[v]=min(ds[v],cap+((P|A)&inc[v]&cat[2]).bit_count())
        x,y=sorted(mp[w] for w in bits(f[low[0]]))
        extra=int((x,y) in es and bool(P>>es.index((x,y))&1) and left>0)
        dsum=min(ds[x]+ds[y],sum(x in e for e in H)+sum(y in e for e in H)+min(left,sum(bool(g&(inc[x]|inc[y])) for g in groups))+extra)
        assert dsum<K
    assert visited==nodes,(kind,i,m,c,visited,nodes)
    return {"key":[i,m,c],"kind":kind,"nodes":nodes,"clauses":len(clauses),"terminal_types":dict(counter),"seconds":round(time.monotonic()-t0,3)}
def tasks():
    seen=set()
    for filename,kind in [("round4_combined.jsonl","combined"),("round4_geom_cert.jsonl","geom")]:
        for line in (ROOT/filename).open():
            row=json.loads(line);k=tuple(row[:3])
            if expected.get(k)==kind:assert k not in seen;seen.add(k);yield kind,row
    with gzip.open(ROOT/"round5_selected_proofs.jsonl.gz","rt") as z:
        for line in z:
            kind,row=json.loads(line);k=tuple(row[:3]);assert expected[k]==kind and k not in seen;seen.add(k);yield kind,row
    assert seen==set(expected)
done={}
with concurrent.futures.ProcessPoolExecutor(max_workers=a.workers) as pool,(a.out/"results.jsonl").open("w") as output:
    it=iter(tasks());active=set();finished=False
    while not finished or active:
        while not finished and len(active)<a.workers:
            try:task=next(it)
            except StopIteration:finished=True;break
            active.add(pool.submit(check,task))
        ready,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
        for future in ready:
            active.remove(future);r=future.result();key=tuple(r["key"]);assert key not in done;done[key]=r
            output.write(json.dumps(r)+"\n");output.flush()
            print("PASS REFUTATION",len(done),r,flush=True)
assert set(done)==set(expected)
print("INDEPENDENT REFUTATION TREE SEMANTICS PASSED",len(done),"nodes",sum(x["nodes"] for x in done.values()),"clause occurrences",sum(x["clauses"] for x in done.values()),flush=True)
