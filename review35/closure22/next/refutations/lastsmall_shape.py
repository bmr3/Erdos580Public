"""Independent rooted-tree comparison and the small-cut integer checks."""
import csv,itertools,pathlib,sys
assert not sys.flags.optimize and len(sys.argv)==2
B=pathlib.Path(sys.argv[1]);n=17
def rooted(adj,v,p=-1):return tuple(sorted(rooted(adj,w,v) for w in adj[v] if w!=p))
half=[set() for _ in range(6)]
for u,v in [(0,1),(1,2),(2,3),(3,4),(2,5)]:half[u].add(v);half[v].add(u)
assert rooted(half,0)==rooted(half,4)
assert {v for v in range(6) if rooted(half,v)==rooted(half,0)}=={0,4}
rows=[r for r in csv.DictReader((B/"35/target35/rows.csv").open()) if int(r["index"])==1959 and int(r["m"]) in (60,61)]
assert len(rows)==2 and {int(r["m"]) for r in rows}=={60,61}
for r in rows:
    T=[set() for _ in range(n)];st=[];lay=tuple(map(int,r["layout"].split()));assert len(lay)==n
    for v,d in enumerate(lay):
        assert (v==d==0) or 1<=d<=len(st);st=st[:d]
        if v:T[v].add(st[-1]);T[st[-1]].add(v)
        st.append(v)
    keep={v for v in range(n) if len(T[v])>1};assert len(keep)==13
    F=[adj&keep for adj in T]
    candidates=[]
    for v in keep:
        if len(T[v])!=2 or len(F[v])!=2:continue
        roots=sorted(F[v]);parts=[]
        for r0 in roots:
            todo=[r0];visited={v}
            while todo:
                w=todo.pop()
                if w in visited:continue
                visited.add(w);todo.extend(F[w]-visited)
            parts.append(visited-{v})
        if [len(p) for p in parts]!=[6,6] or parts[0]&parts[1] or parts[0]|parts[1]!=keep-{v}:continue
        if all(rooted(F,r0,v)==rooted(half,0) for r0 in roots):candidates.append((v,roots))
    assert candidates
    m=int(r["m"])
    for y in range(4):
        # Remove two C vertices covering at most three crossing edges except
        # at most one crossing-incident C vertex. K10 loses <=17 edges.
        x_min=m-y-21;z_min=m-y-45
        assert x_min-17>8*(6-2)//2 and z_min>=12
        # Two available interchangeable roots, at most one bad root per side.
        assert (10-1)+(7-1+1)<n
    print("LAST-SMALL ROOTED HALVES AND CUT ARITHMETIC PASS",m,candidates)
