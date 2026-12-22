"""Exact selected unconditioned profile-branch input domain."""
import csv,collections,json,pathlib
def build(F: pathlib.Path):
    B=F/"base"
    files={14:B/"29/target41/target29.csv",15:B/"31/target31/closed_final.csv",
           16:B/"33/target33/closed_final.csv",17:B/"audit/resolved_full.csv"}
    counts={14:4752,15:20582,16:93181,17:387687}
    result={}
    for k,path in files.items():
        layouts={};domain=set()
        for r in csv.DictReader(path.open()):
            i,m=int(r["index"]),int(r["m"])
            layout=tuple(map(int,r["layout"].split()))
            assert len(layout)==k and layouts.setdefault(i,layout)==layout
            if k!=14:
                for c,v in json.loads(r["branches"]).items():
                    if v=="cycle profiles":
                        z=(i,int(c),m);assert z not in domain;domain.add(z)
        if k==14:
            for r in csv.DictReader((F/"profiles/profile_fresh_status_14.csv").open()):
                if r["status"]!="alternative":
                    z=tuple(int(r[v]) for v in ("index","c","m"));assert z not in domain;domain.add(z)
        assert len(domain)==counts[k]
        grouped=collections.defaultdict(list)
        for i,c,m in sorted(domain):grouped[i,c].append(m)
        result[k]=(layouts,grouped)
    return result

def line(k,seq,layout,c,ms,mode):
    adj=[set() for _ in layout];st=[]
    assert len(layout)==k
    for v,d in enumerate(layout):
        assert (v==d==0) or 1<=d<=len(st)
        st=st[:d]
        if v:adj[v].add(st[-1]);adj[st[-1]].add(v)
        st.append(v)
    F=[v for v in range(k) if len(adj[v])>1]
    t=[sum(1<<j for j,w in enumerate(F) if w in adj[v]) for v in F]
    marks=[len(adj[v]-set(F)) for v in F]
    return " ".join(map(str,[seq,c,len(F),mode,0,len(ms),*t,*marks,*ms]))+"\n"
