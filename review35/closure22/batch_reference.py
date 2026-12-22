"""Execute all selected mode-1 conditioned premises in fresh independent batches.

The frozen positive-result column is never read. Only identity/density columns
define the domain. A shard is successful if every regenerated output is 1, its
sequence exactly matches the input, and the process exits zero. Successful
shards may be preserved between invocations, bound to an exact input and binary
digest; failed shards must be diagnosed rather than marked accepted.
"""
import argparse, concurrent.futures, csv, hashlib, json, os, pathlib, subprocess, sys, time
assert not sys.flags.optimize
p=argparse.ArgumentParser()
p.add_argument("base",type=pathlib.Path);p.add_argument("checkpoint",type=pathlib.Path)
p.add_argument("binary",type=pathlib.Path);p.add_argument("out",type=pathlib.Path)
p.add_argument("--workers",type=int,default=7);p.add_argument("--chunk",type=int,default=250)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
rows={}
for row in csv.DictReader((a.base/"35/target35/rows.csv").open()):
    key=int(row["index"]);layout=tuple(map(int,row["layout"].split()))
    assert rows.setdefault(key,layout)==layout
records=[]
seen=set();premises=0
for item in map(json.loads,a.checkpoint.open()):
    i,c,e,mode,ms=item[:5]
    if mode!=1:continue
    key=i,c,tuple(map(tuple,e)),mode
    assert key not in seen and len(ms)==len(set(ms)) and ms
    seen.add(key);premises+=len(ms)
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
    seq=len(records)
    line=" ".join(map(str,[seq,c,len(keep),mode,len(e),len(ms),*t,*marks,*[v for edge in e for v in edge],*ms]))+"\n"
    records.append((seq,len(ms),line,[i,c,e,mode,ms]))
assert len(records)==44120 and premises==225818
identity={"version":1,"domain_sha256":sha(a.checkpoint),"binary_sha256":sha(a.binary),
          "rows_sha256":sha(a.base/"35/target35/rows.csv"),"chunk":a.chunk,
          "groups":len(records),"premises":premises}
identity_path=a.out/"identity.json"
if identity_path.exists():assert json.loads(identity_path.read_text())==identity
else:identity_path.write_text(json.dumps(identity,sort_keys=True)+"\n")
chunks=[records[i:i+a.chunk] for i in range(0,len(records),a.chunk)]
def verify(data,output):
    expected={r[0]:r[1] for r in data}
    got={}
    for line in output.splitlines():
        seq,n,*bits=map(int,line.split())
        assert seq in expected and seq not in got and n==expected[seq] and len(bits)==n and all(b in (0,1) for b in bits)
        got[seq]=bits
    assert set(got)==set(expected)
    return sum(sum(bs) for bs in got.values()),sum(len(bs) for bs in got.values()),[i for i,bs in got.items() if not all(bs)]
def work(pair):
    index,data=pair
    where=a.out/f"{index:04d}";where.mkdir(exist_ok=True)
    inp=where/"input.txt";result=where/"result.txt";err=where/"stderr.log";rcfile=where/"exit.txt";meta=where/"accepted.json"
    data_text="".join(r[2] for r in data)
    if inp.exists():assert inp.read_text()==data_text
    else:inp.write_text(data_text)
    if meta.exists():
        stored=json.loads(meta.read_text());assert rcfile.read_text().strip()=="0"
        assert stored["input_sha256"]==sha(inp) and stored["result_sha256"]==sha(result)
        yes,total,missing=verify(data,result.read_text());assert not missing
        assert (stored["groups"],stored["premises"])==(len(data),total)
        return index,stored,True
    if result.exists() or rcfile.exists():raise RuntimeError(f"shard {index}: interrupted or failed; inspect prior outputs")
    now=time.monotonic()
    with inp.open("rb") as fi,result.open("xb") as fo,err.open("xb") as fe:
        run=subprocess.run([str(a.binary.resolve())],stdin=fi,stdout=fo,stderr=fe)
    rcfile.write_text(str(run.returncode)+"\n")
    if run.returncode!=0:raise RuntimeError(f"shard {index} process exit {run.returncode}")
    yes,total,missing=verify(data,result.read_text())
    if missing:
        (where/"unresolved.json").write_text(json.dumps([records[j][3] for j in missing])+"\n")
        raise RuntimeError(f"shard {index}: {len(missing)} unresolved groups")
    info=dict(groups=len(data),premises=total,input_sha256=sha(inp),result_sha256=sha(result),seconds=round(time.monotonic()-now,3))
    tmp=where/"accepted.tmp";tmp.write_text(json.dumps(info,sort_keys=True)+"\n");tmp.replace(meta)
    return index,info,False
done={}
with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
    # Limit in-flight tasks so an early failure doesn't launch the entire domain.
    pending={}
    next_chunk=0
    while next_chunk<len(chunks) or pending:
        while next_chunk<len(chunks) and len(pending)<a.workers:
            fu=pool.submit(work,(next_chunk,chunks[next_chunk]));pending[fu]=next_chunk;next_chunk+=1
        finished,_=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
        for fu in finished:
            index,info,resumed=fu.result();pending.pop(fu);done[index]=info
            print(f"PASS shard {index:04d} {info['groups']} groups {info['premises']} premises {info['seconds']}s {'reused checked shard' if resumed else 'fresh'} | accumulated {sum(x['groups'] for x in done.values())}/{len(records)} groups",flush=True)
assert len(done)==len(chunks)
assert sum(r["groups"] for r in done.values())==len(records)
assert sum(r["premises"] for r in done.values())==premises
a.out.joinpath("manifest.json").write_text(json.dumps({"identity":identity,"shards":{str(i):r for i,r in sorted(done.items())}},sort_keys=True,indent=2)+"\n")
print("ALL CONDITIONED MODE-1 REFERENCE PASSED",len(records),premises,flush=True)
