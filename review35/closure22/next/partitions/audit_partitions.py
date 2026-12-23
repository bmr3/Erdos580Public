"""Independently expand every special-partition orbit, validate explicit
witness maps and exact profile keys, then recompute all 130 capped premises.
Only the frozen witness / domain inputs are read, never positive result rows.
"""
import argparse,ast,collections,concurrent.futures,csv,functools,hashlib,itertools,json,pathlib,subprocess,sys,time
assert not sys.flags.optimize
p=argparse.ArgumentParser();p.add_argument("B",type=pathlib.Path);p.add_argument("binary",type=pathlib.Path);p.add_argument("out",type=pathlib.Path);p.add_argument("--workers",type=int,default=6);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
K=17;P=a.B/"audit/special_partitions";keys={};layouts={}
for row in csv.DictReader((a.B/"audit/resolved_full.csv").open()):
    i,m=int(row["index"]),int(row["m"]);lay=tuple(map(int,row["layout"].split()))
    assert layouts.setdefault(i,lay)==lay
    for c,route in json.loads(row["branches"]).items():
        if route in ("round4 outside path-star split","round4 chord star split"):
            key=i,int(c),m;assert key not in keys;keys[key]=route
assert len(keys)==19
# Parse the separately audited geometry table, avoiding the original selector.
GEOM=ast.literal_eval((a.B/"phase5/geom17_cpp.h").read_text().split("=",1)[1].strip().rstrip(";").replace("{","[").replace("}","]"))
def norm(e):return tuple(sorted(tuple(sorted(x)) for x in e))
def cycle(c):return norm((v,(v+1)%c) for v in range(c))
def tree(i):
    adj=[set() for _ in range(K)];stack=[];lay=layouts[i];assert len(lay)==K
    for v,d in enumerate(lay):
        assert (v==d==0) or 1<=d<=len(stack)
        stack=stack[:d]
        if v:adj[v].add(stack[-1]);adj[stack[-1]].add(v)
        stack.append(v)
    F=[v for v in range(K) if len(adj[v])>1]
    t=[sum(1<<j for j,w in enumerate(F) if w in adj[v]) for v in F]
    marks=[len(adj[v]-set(F)) for v in F]
    return t,marks
@functools.lru_cache(None)
def subset_up_to_sym(c,E,Q):
    # Test actual injective placements, rather than comparing canonical names.
    E=set(E);ext=sorted({v for e in Q for v in e if v>=c})
    available=sorted({v for e in E for v in e if v>=c})
    for pp in itertools.permutations(available,len(ext)):
        d=dict(zip(ext,pp))
        for shift in range(c):
            for sign in (1,-1):
                def f(v):return (shift+sign*v)%c if v<c else d[v]
                if all(tuple(sorted((f(u),f(v)))) in E for u,v in Q):return True
    return False
def valid_triples(c,m,f,xcap=999):
    q=K-c
    for y in range(q*(c//2)+1):
        for z in range(q*(q-1)//2+1):
            x=m-y-z
            if c<=x<=min(xcap,c*(c-1)//2,GEOM[c][y][z]) and (c<f or 2*x<=c*(f-2)):
                yield x,y,z
@functools.lru_cache(None)
def patterns(c,n):
    return {p for p in itertools.combinations(range(c),n)
            if all((u-v)%c not in (1,c-1) for u,v in itertools.combinations(p,2))}
def orbit(c,pat):
    return {tuple(sorted((s*v+j)%c for v in pat)) for j in range(c) for s in (-1,1)}
claims=set();seen=set();stats=collections.Counter();orbit_total=0
for i,c,m,typ,records in map(json.loads,(P/"partition_dependencies.jsonl").open()):
    key=i,c,m;assert key in keys and key not in seen;seen.add(key)
    assert (typ=="R" and keys[key]=="round4 outside path-star split") or (typ=="star" and keys[key]=="round4 chord star split")
    t,marks=tree(i);f=len(t);q=K-c
    xmax=min(c*(c-1)//2,c*(f-2)//2 if c>=f else 999)
    if typ=="R" and c==f:
        assert i==38002 and c==f==12 and m in (66,67,71) and max(x.bit_count() for x in t)==4
        xmax=55
    triples=list(valid_triples(c,m,f,xmax))
    required=set();expanded=set()
    if typ=="R":
        for p0 in range(1,q+1):
            for n0 in range(c//2+1):
                if not any(n0<=y<=q*n0 and p0-1<=z<=q*(p0-1)//2 for x,y,z in triples):continue
                for v0 in (range(c,K) if n0 else (c,)):
                    for pat0 in patterns(c,n0):required.add((p0,n0,v0,pat0))
    else:
        assert triples
        x0=min(x for x,y,z in triples);n0=(2*(x0-c)+c-1)//c
        required=set(itertools.combinations(range(2,c-1),n0))
    for r in records:
        if typ=="R":
            p0,n0,v0,pat,w=r;pat=tuple(pat)
            assert 1<=p0<=q and len(pat)==n0 and pat in patterns(c,n0) and c<=v0<K
            if n0==0:
                assert v0==c;vs=[c]
            elif v0<c+p0:vs={v0,2*c+p0-1-v0}
            else:vs=range(c+p0,K)
            ob={(p0,n0,v,pp) for v in vs for pp in orbit(c,pat)}
            E=norm([*( (v,v+1) for v in range(c,c+p0-1)),*((v0,u) for u in pat)])
            caps=(xmax,q*n0,q*(p0-1)//2)
        else:
            pat,w=r;pat=tuple(pat);assert len(pat)==n0 and pat in required
            ob={pat,tuple(sorted(c-v for v in pat))}
            E=norm((0,v) for v in pat);caps=(999,999,999)
        assert ob<=required and not expanded.intersection(ob);expanded.update(ob)
        kind=w[0];Q=norm(w[1]);stats[kind]+=1
        assert len(Q)==len(set(Q)) and all(0<=u<v<K and (u,v) not in cycle(c) for u,v in Q)
        if kind=="profile":
            assert Q==E and tuple(w[3])==caps and w[2] in (1,2)
            claims.add((i,c,m,Q,w[2],caps))
        else:
            assert subset_up_to_sym(c,E,Q),("not transported",key,E,Q,w)
            if kind=="conditional":
                assert w[2] in (1,2);claims.add((i,c,m,Q,w[2],(999,999,999)))
            else:
                assert kind in ("core","cycle")
                host=set(cycle(c))|set(Q);mp=w[2]
                assert len(mp)==len(set(mp)) and all(0<=v<K for v in mp)
                if kind=="core":
                    assert len(mp)==f
                    assert all(tuple(sorted((mp[u],mp[v]))) in host for u in range(f) for v in range(u+1,f) if t[u]>>v&1)
                else:
                    assert c<len(mp)<=K and all(tuple(sorted((u,v))) in host for u,v in zip(mp,mp[1:]+mp[:1]))
    assert expanded==required,(key,len(expanded),len(required))
    orbit_total+=len(expanded)
    print("EXPANDED PARTITION",key,len(records),"representatives",len(expanded),"labelled configurations",flush=True)
assert seen==set(keys)
groups={}
for i,c,e,mode,caps,ms in map(json.loads,(P/"partition_tasks.jsonl").open()):
    key=i,c,norm(e),mode,tuple(caps)
    assert key not in groups and ms and len(ms)==len(set(ms))
    groups[key]=ms
assert len(groups)==70 and sum(map(len,groups.values()))==130
assert claims=={(i,c,m,e,mode,caps) for (i,c,e,mode,caps),ms in groups.items() for m in ms}
assert stats=={"conditional":3146,"profile":118,"core":1190}
print("EXACT PARTITION COVERAGE",len(seen),orbit_total,"labels",dict(stats),"jobs",len(groups),"premises",len(claims),flush=True)
def job(item):
    seq,((i,c,e,mode,caps),ms)=item;t,marks=tree(i)
    record=" ".join(map(str,[seq,c,len(t),mode,len(e),len(ms),*caps,*t,*marks,*(v for ed in e for v in ed),*ms]))+"\n"
    start=time.monotonic()
    result=subprocess.run([str(a.binary.resolve())],input=record,text=True,capture_output=True)
    assert result.returncode==0,(seq,result.returncode,result.stderr)
    fields=list(map(int,result.stdout.split()))
    assert fields[:2]==[seq,len(ms)] and len(fields)==len(ms)+2 and all(b in (0,1) for b in fields[2:])
    return {"seq":seq,"key":[i,c,e,mode,caps,ms],"input":record,"output":result.stdout,"process_exit":result.returncode,
            "seconds":round(time.monotonic()-start,3),"stderr":result.stderr}
done=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool,(a.out/"results.jsonl").open("w") as out:
    futures=[pool.submit(job,x) for x in enumerate(sorted(groups.items()))]
    for fu in concurrent.futures.as_completed(futures):
        r=fu.result();done.append(r);out.write(json.dumps(r)+"\n");out.flush()
        bits=list(map(int,r["output"].split()))[2:];print("FRESH PARTITION PREMISE",r["seq"],sum(bits),"/",len(bits),r["seconds"],"s",flush=True)
assert len(done)==70 and len({r["seq"] for r in done})==70
assert sum(sum(map(int,r["output"].split()[2:])) for r in done)==130
print("ALL 19 SPECIAL PARTITIONS, 70 GROUPS AND 130 FRESH PREMISES PASSED",flush=True)
