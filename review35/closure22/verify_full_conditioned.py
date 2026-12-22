"""Check the union of ALL fresh conditioned reference results (not receipt counts)."""
import argparse, csv, hashlib, json, pathlib, sys
assert not sys.flags.optimize
p=argparse.ArgumentParser()
p.add_argument("checkpoint",type=pathlib.Path)
p.add_argument("one",type=pathlib.Path)
p.add_argument("two",type=pathlib.Path)
p.add_argument("--base",type=pathlib.Path,help="reconstruct compact archived input rows from frozen extraction")
a=p.parse_args()
def key(i,c,e,mode):return i,c,tuple(map(tuple,e)),mode
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
domain={}; one=[]; two={}
for i,c,e,mode,ms,*_ in map(json.loads,a.checkpoint.open()):
    k=key(i,c,e,mode)
    assert mode in (1,2) and k not in domain and ms and len(ms)==len(set(ms))
    domain[k]=tuple(ms)
    if mode==1:one.append((k,tuple(ms)))
    else:two[k]=tuple(ms)
assert len(domain)==44176 and sum(map(len,domain.values()))==225953
manifest=json.loads((a.one/"manifest.json").read_text())
ident=manifest["identity"]
assert ident["domain_sha256"]==sha(a.checkpoint)
assert (ident["groups"],ident["premises"])==(44120,225818)
chunk=ident["chunk"]
shards=manifest["shards"]
assert set(shards)=={str(i) for i in range((len(one)+chunk-1)//chunk)}
layouts={}
if a.base:
    for row in csv.DictReader((a.base/"35/target35/rows.csv").open()):
        i=int(row["index"]);lay=tuple(map(int,row["layout"].split()))
        assert layouts.setdefault(i,lay)==lay
def make_input(seq,k,ms):
    i,c,e,mode=k;lay=layouts[i];assert len(lay)==17
    adj=[set() for _ in lay];st=[]
    for v,d in enumerate(lay):
        assert (v==d==0) or 1<=d<=len(st)
        st=st[:d]
        if v:adj[v].add(st[-1]);adj[st[-1]].add(v)
        st.append(v)
    keep=[v for v in range(17) if len(adj[v])>1]
    t=[sum(1<<j for j,w in enumerate(keep) if w in adj[v]) for v in keep]
    marks=[len(adj[v]-set(keep)) for v in keep]
    return " ".join(map(str,[seq,c,len(keep),mode,len(e),len(ms),*t,*marks,*[v for edge in e for v in edge],*ms]))
accepted={}
for index,offset in enumerate(range(0,len(one),chunk)):
    folder=a.one/f"{index:04d}"; meta=shards[str(index)]
    assert (folder/"exit.txt").read_text().strip()=="0"
    assert sha(folder/"result.txt")==meta["result_sha256"]
    expected=one[offset:offset+chunk]
    if (folder/"input.txt").exists():
        assert sha(folder/"input.txt")==meta["input_sha256"]
        inputs=(folder/"input.txt").read_text().splitlines()
    else:
        assert a.base
        inputs=[make_input(seq,k,ms) for seq,(k,ms) in enumerate(expected,offset)]
        assert hashlib.sha256(("\n".join(inputs)+"\n").encode()).hexdigest()==meta["input_sha256"]
    outputs=(folder/"result.txt").read_text().splitlines()
    assert len(inputs)==len(outputs)==len(expected)==meta["groups"]
    assert meta["premises"]==sum(len(ms) for _,ms in expected)
    for seq,(inp,out,(k,ms)) in enumerate(zip(inputs,outputs,expected,strict=True),offset):
        fields=list(map(int,inp.split()))
        s,c,f,mode,ne,nm=fields[:6]; edges=tuple(zip(fields[6+2*f:6+2*f+2*ne:2],fields[7+2*f:6+2*f+2*ne:2]))
        assert (s,c,edges,mode,nm,tuple(fields[6+2*f+2*ne:]))==(seq,k[1],k[2],1,len(ms),ms)
        assert list(map(int,out.split()))==[seq,len(ms)]+[1]*len(ms)
        assert k not in accepted;accepted[k]=ms
assert len(accepted)==44120 and sum(map(len,accepted.values()))==225818
print("PASS raw mode-1 results and input identities",len(accepted),sum(map(len,accepted.values())))
seen={}
for r in map(json.loads,a.two.open()):
    k=key(*r["key"]);ms=tuple(r["ms"])
    assert k in two and k not in seen and k not in accepted and two[k]==ms
    assert r["returncode"]==0 and r["result"]==[1]*len(ms)
    seen[k]=ms
assert seen==two and len(seen)==56 and sum(map(len,seen.values()))==135
assert {**accepted,**seen}==domain
print("PASS raw mode-2 results and exact disjoint union",len(seen),sum(map(len,seen.values())))
print("ALL CONDITIONED REFERENCE IDENTITIES PASSED",len(domain),sum(map(len,domain.values())))
