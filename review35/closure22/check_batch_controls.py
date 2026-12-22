"""Run four changed-mode controls on the optimized batch engine itself."""
import csv,json,pathlib,subprocess,sys
assert not sys.flags.optimize and len(sys.argv)==5
B,J,controls,binary=map(pathlib.Path,sys.argv[1:])
layout={}
for r in csv.DictReader((B/"35/target35/rows.csv").open()):
    i=int(r["index"]);lay=tuple(map(int,r["layout"].split()));assert layout.setdefault(i,lay)==lay
def key(i,c,e,mode):return i,c,tuple(map(tuple,e)),mode
domain={key(i,c,e,mode):tuple(ms) for i,c,e,mode,ms,*_ in map(json.loads,J.open())}
data=[];n=0
for r in map(json.loads,controls.open()):
    i,c,e,mode=key(*r["key"]);ms=tuple(r["ms"]);assert mode==2 and domain[i,c,e,mode]==ms
    assert r["executed_mode"]==1 and r["result"]==[0]*len(ms)
    lay=layout[i];adj=[set() for _ in lay];st=[]
    for v,d in enumerate(lay):
        assert (v==d==0) or 1<=d<=len(st)
        st=st[:d]
        if v:adj[v].add(st[-1]);adj[st[-1]].add(v)
        st.append(v)
    keep=[v for v in range(17) if len(adj[v])>1]
    t=[sum(1<<j for j,w in enumerate(keep) if w in adj[v]) for v in keep]
    marks=[len(adj[v]-set(keep)) for v in keep]
    seq=len(data);n+=len(ms)
    data.append((" ".join(map(str,[seq,c,len(keep),1,len(e),len(ms),*t,*marks,*[v for edge in e for v in edge],*ms]))+"\n", [seq,len(ms)]+[0]*len(ms)))
assert len(data)==4 and n==22
r=subprocess.run([str(binary.resolve())],input="".join(x[0] for x in data),text=True,capture_output=True)
assert r.returncode==0 and [list(map(int,l.split())) for l in r.stdout.splitlines()]==[x[1] for x in data]
print(r.stdout,end="")
print("BATCH NEGATIVE CONTROLS PASSED: 22 open necessary tests, zero false exclusions")
