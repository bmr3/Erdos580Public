"""Compute reference results for the exact unconditioned profile domain.

Phase 1: one-mask reference across every profile branch. A zero is an open
necessary test. Phase 2: only the exact previously open domain, using the
two-mask reference. Preserve outputs and explicitly report unresolved results.
"""
import argparse,collections,concurrent.futures,hashlib,json,pathlib,subprocess,sys,time
from profile_domain import build,line
assert not sys.flags.optimize
p=argparse.ArgumentParser()
p.add_argument("F",type=pathlib.Path);p.add_argument("binary_dir",type=pathlib.Path);p.add_argument("out",type=pathlib.Path)
p.add_argument("--workers",type=int,default=7);p.add_argument("--chunk",type=int,default=250)
p.add_argument("--from-open",type=pathlib.Path)
p.add_argument("--reuse-completed",type=pathlib.Path,help="prior directory of completed shards; replay only verified identical inputs and binaries")
a=p.parse_args(); mode=2 if a.from_open else 1
a.out.mkdir(parents=True,exist_ok=False)
source=build(a.F)
restrict=None
if a.from_open:
    restrict={}
    for k,i,c,ms in map(json.loads,a.from_open.open()):
        key=int(k),int(i),int(c);assert key not in restrict and ms and len(ms)==len(set(ms))
        restrict[key]=list(ms)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
jobs={};chunks=[]
for k,(layouts,grouped) in source.items():
    rows=[]
    for (i,c),ms in grouped.items():
        if restrict is not None:
            if (k,i,c) not in restrict:continue
            changed=restrict.pop((k,i,c));assert set(changed)<=set(ms);ms=changed
        seq=len(rows);rows.append((seq,i,c,ms,line(k,seq,layouts[i],c,ms,mode)))
    jobs[k]=rows
    for offset in range(0,len(rows),a.chunk):
        chunks.append((k,offset//a.chunk,rows[offset:offset+a.chunk]))
assert not restrict
total=sum(len(row[3]) for rows in jobs.values() for row in rows)
if mode==1:assert total==506202
identity={"mode":mode,"total":total,"group_count":sum(map(len,jobs.values())),"binary":{k:sha(a.binary_dir/f"reference-k{k}") for k in jobs}}
a.out.joinpath("identity.json").write_text(json.dumps(identity,sort_keys=True)+"\n")
if a.reuse_completed:
    assert json.loads((a.reuse_completed/"identity.json").read_text())==json.loads(json.dumps(identity)), "prior identity mismatch"
def work(task):
    k,idx,rows=task
    folder=a.out/f"{k}-{idx:04d}";folder.mkdir()
    inp=folder/"input.txt";out=folder/"result.txt";err=folder/"stderr.log"
    inp.write_text("".join(r[4] for r in rows))
    now=time.monotonic()
    old=a.reuse_completed/folder.name if a.reuse_completed else None
    prior=None
    if old and (old/"receipt.json").exists():
        prior=json.loads((old/"receipt.json").read_text())
        assert (old/"exit.txt").read_text().strip()=="0"
        assert prior["input_sha256"]==sha(inp) and prior["output_sha256"]==sha(old/"result.txt")
        out.write_bytes((old/"result.txt").read_bytes())
        (folder/"exit.txt").write_text("0\n")
    else:
        with inp.open("rb") as fi,out.open("xb") as fo,err.open("xb") as fe:
            result=subprocess.run([str((a.binary_dir/f"reference-k{k}").resolve())],stdin=fi,stdout=fo,stderr=fe)
        (folder/"exit.txt").write_text(str(result.returncode)+"\n")
        if result.returncode:raise RuntimeError((k,idx,result.returncode))
    op=[];passed=0
    values=out.read_text().splitlines()
    assert len(values)==len(rows)
    for text,(exp,i,c,ms,_) in zip(values,rows,strict=True):
        seq,n,*bs=map(int,text.split())
        assert seq==exp and n==len(ms)==len(bs) and all(b in (0,1) for b in bs)
        remained=[m for m,b in zip(ms,bs,strict=True) if not b]
        passed+=sum(bs)
        if remained:op.append([k,i,c,remained])
    info={"groups":len(rows),"premises":sum(len(r[3]) for r in rows),"accepted":passed,"open":sum(len(r[3]) for r in op),"input_sha256":sha(inp),"output_sha256":sha(out),"seconds":round(time.monotonic()-now,3)}
    assert info["accepted"]+info["open"]==info["premises"]
    (folder/"open.jsonl").write_text("".join(json.dumps(r)+"\n" for r in op))
    if prior:
        assert {k:v for k,v in info.items() if k!="seconds"}=={k:v for k,v in prior.items() if k!="seconds"}
        info=prior
    tmp=folder/"receipt.tmp";tmp.write_text(json.dumps(info,sort_keys=True)+"\n"); tmp.replace(folder/"receipt.json")
    return k,idx,info,op
done={};opened=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
    pending={};n=0
    while n<len(chunks) or pending:
        while n<len(chunks) and len(pending)<a.workers:
            fu=pool.submit(work,chunks[n]);pending[fu]=1;n+=1
        finished,_=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
        for fu in finished:
            k,idx,info,op=fu.result();pending.pop(fu);done[k,idx]=info;opened.extend(op)
            print("DONE",k,idx,info["groups"],info["premises"],"positive",info["accepted"],"open",info["open"],info["seconds"],"s",f"progress {sum(r['premises'] for r in done.values())}/{total}",flush=True)
assert len(done)==len(chunks) and sum(r["premises"] for r in done.values())==total
assert len({(k,i,c) for k,i,c,ms in opened})==len(opened)
a.out.joinpath("open.jsonl").write_text("".join(json.dumps(r)+"\n" for r in sorted(opened)))
summary={}
for k,rows in jobs.items():
    parts=[v for (kk,_),v in done.items() if kk==k]
    summary[k]={t:sum(r[t] for r in parts) for t in ("groups","premises","accepted","open")}
    print("ORDER",k,summary[k],flush=True)
manifest={"identity":identity,"summary":summary,"shards":{f"{k}-{j:04d}":v for (k,j),v in sorted(done.items())}}
a.out.joinpath("manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
assert sum(x["open"] for x in summary.values())==sum(len(row[3]) for row in opened)
print("REFERENCE COMPLETE", "mode",mode,"accepted",sum(x["accepted"] for x in summary.values()),"open",sum(x["open"] for x in summary.values()),"domain",total,flush=True)
# Zero means completed arithmetic evaluation, not exclusion of open cases.
