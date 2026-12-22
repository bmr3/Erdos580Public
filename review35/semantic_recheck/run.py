"""Fresh reference check of selected k=17 conditioned jobs.

Usage: python3 run.py BASE CHECKPOINT REFERENCE OUTPUT [--all-two] [--limit N]
Reads keys and density lists solely to define the domain; ignores stored positive
fields. Never treats a surviving necessary condition or a timeout as exclusion.
"""
import argparse, csv, concurrent.futures, json, pathlib, subprocess, time
p=argparse.ArgumentParser()
p.add_argument("base",type=pathlib.Path);p.add_argument("checkpoint",type=pathlib.Path)
p.add_argument("reference",type=pathlib.Path);p.add_argument("output",type=pathlib.Path)
p.add_argument("--all-two",action="store_true");p.add_argument("--limit",type=int,default=0)
p.add_argument("--stratified-one",action="store_true")
p.add_argument("--negative-one-control",action="store_true")
p.add_argument("--workers",type=int,default=2);p.add_argument("--timeout",type=int,default=180)
a=p.parse_args()
assert not a.output.exists()
rows={}
for row in csv.DictReader((a.base/"35/target35/rows.csv").open()):
    key=int(row["index"]);layout=tuple(map(int,row["layout"].split()))
    assert rows.setdefault(key,layout)==layout
jobs=[]
for i,c,e,mode,ms,_ in map(json.loads,a.checkpoint.open()):
    if mode!=(2 if a.all_two or a.negative_one_control else 1):continue
    jobs.append((i,c,e,mode,ms))
if a.negative_one_control:
    assert not a.all_two and not a.limit and not a.stratified_one
    jobs=jobs[:4]
    assert len(jobs)==4 and sum(len(j[-1]) for j in jobs)==22
if a.stratified_one:
    assert not a.all_two and not a.limit and not a.negative_one_control
    strata={}
    for job in jobs:
        i,c,e,mode,ms=job
        # Number of edges incident at each vertex from the tree layout.
        deg=[0]*17;st=[]
        for v,d in enumerate(rows[i]):
            st=st[:d]
            if v: deg[v]+=1;deg[st[-1]]+=1
            st.append(v)
        key=(sum(x>1 for x in deg),len(e))
        strata.setdefault(key,[]).append(job)
    jobs=[job for key,grp in sorted(strata.items()) for job in (grp[:1]+grp[-1:] if len(grp)>1 else grp)]
    assert len(strata)==10 and len(jobs)==20 and sum(len(j[-1]) for j in jobs)==48
    print("Selected mode-1 strata",sorted(strata),flush=True)
if a.limit:jobs=jobs[:a.limit]
if a.all_two and not a.limit:assert len(jobs)==56 and sum(len(j[-1]) for j in jobs)==135
assert len(jobs)==len({(i,c,tuple(map(tuple,e)),mode) for i,c,e,mode,ms in jobs})
def job(row):
    i,c,e,mode,ms=row
    lay=rows[i];assert len(lay)==17
    adj=[set() for _ in lay];stack=[]
    for v,d in enumerate(lay):
        assert (v==d==0) or 1<=d<=len(stack)
        stack=stack[:d]
        if v:adj[v].add(stack[-1]);adj[stack[-1]].add(v)
        stack.append(v)
    keep=[v for v in range(17) if len(adj[v])>1]
    t=[sum(1<<j for j,w in enumerate(keep) if w in adj[v]) for v in keep]
    marks=[len(adj[v]-set(keep)) for v in keep]
    executed_mode=1 if a.negative_one_control else mode
    inp=" ".join(map(str,[c,len(keep),executed_mode,len(e),len(ms),*t,*marks,*[v for edge in e for v in edge],*ms]))+"\n"
    now=time.monotonic()
    try:
        res=subprocess.run([str(a.reference.resolve())],input=inp,text=True,capture_output=True,timeout=a.timeout)
        out=list(map(int,res.stdout.split())) if res.returncode==0 else []
        return dict(key=row[:4],ms=ms,result=out,returncode=res.returncode,seconds=round(time.monotonic()-now,2),stderr=res.stderr.strip())
    except subprocess.TimeoutExpired:return dict(key=row[:4],ms=ms,result=[],returncode=124,seconds=round(time.monotonic()-now,2),stderr="timeout")
with a.output.open("x",buffering=1) as f,concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
    n=0;prem=0;failure=0
    for result in pool.map(job,jobs):
        ok=result["returncode"]==0 and result["result"]==[0 if a.negative_one_control else 1]*len(result["ms"])
        if a.negative_one_control:result["executed_mode"]=1
        f.write(json.dumps(result)+"\n")
        if ok:n+=1;prem+=len(result["ms"])
        else:failure+=1
        print("PASS" if ok else "UNRESOLVED",result,flush=True)
print("NEGATIVE CONTROL" if a.negative_one_control else "REFERENCE","groups",n,"/",len(jobs),"premises",prem,"/",sum(len(j[-1]) for j in jobs),"unresolved",failure,flush=True)
raise SystemExit(bool(failure))
