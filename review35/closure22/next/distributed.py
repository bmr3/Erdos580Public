"""Partition and compute exactly the unconditioned mode-2 jobs not in a
verified checkpoint. No archived positive column is a computational input.
A partition is a disjoint subset of reconstructed 32-group shard identities.
"""
import argparse, collections, concurrent.futures, hashlib, json, pathlib, shutil, subprocess, sys, time
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
from profile_domain import build,line
assert not sys.flags.optimize
R=pathlib.Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser()
p.add_argument("action",choices=["plan","run","merge"])
p.add_argument("F",type=pathlib.Path);p.add_argument("one",type=pathlib.Path);p.add_argument("checkpoint",type=pathlib.Path)
p.add_argument("--parts",type=int,default=20)
p.add_argument("--part",type=int)
p.add_argument("--binary",type=pathlib.Path)
p.add_argument("--workers",type=int,default=3)
p.add_argument("--out",type=pathlib.Path)
p.add_argument("--results",type=pathlib.Path)
p.add_argument("--commit",default="local")
a=p.parse_args()
def sha(x):return hashlib.sha256(x).hexdigest()
def filehash(x):return sha(x.read_bytes())
def dump(p,x):p.write_text(json.dumps(x,sort_keys=True,indent=2)+"\n")
# Independently verify the saved one-mask positives and checkpoint by
# reconstructing every input and matching every process exit/output bit.
subprocess.run([sys.executable,str(R/"verify_unconditioned.py"),str(a.F),str(a.one),str(a.checkpoint)],check=True)
source=build(a.F)
restrict={}
for k,i,c,ms in map(json.loads,(a.one/"open.jsonl").open()):
    key=k,i,c;assert key not in restrict and ms and len(ms)==len(set(ms))
    restrict[key]=ms
allshards={};pending={};done={}
for k,(layouts,domain) in source.items():
    rows=[]
    for (i,c),ms in domain.items():
        if (k,i,c) not in restrict:continue
        ms2=restrict.pop((k,i,c));assert set(ms2)<=set(ms)
        seq=len(rows);rows.append((seq,i,c,ms2,line(k,seq,layouts[i],c,ms2,2)))
    for off in range(0,len(rows),32):
        key=f"{k}-{off//32:04d}"; data=rows[off:off+32];allshards[key]=data
        if (a.checkpoint/key/"receipt.json").is_file():done[key]=data
        else:pending[key]=data
assert not restrict and all(k.startswith("17-") for k in pending)
def size(rows):return sum(len(r[3]) for r in rows)
assert sum(map(size,allshards.values()))==105797
# Round-robin by sorted shard IDs spreads different regions of the domain
# among workers. No job can appear in two partitions.
parts=[[] for _ in range(a.parts)]
for j,key in enumerate(sorted(pending)):parts[j%a.parts].append(key)
assert len(set(k for part in parts for k in part))==sum(map(len,parts))==len(pending)
source_hash=filehash(R/"reference_unconditional.cpp")
geometry_hash=filehash(a.F/"base/phase5/geom17_cpp.h")
plan={"mode":2,"parts":parts,"checkpoint_shards":sorted(done),"checkpoint_premises":sum(map(size,done.values())),
      "pending_count":len(pending),"pending_premises":sum(map(size,pending.values())),
      "source_sha256":source_hash,"geometry_sha256":geometry_hash,
      "checkpoint_identity_sha256":filehash(a.checkpoint/"identity.json"),
      "mode1_open_sha256":filehash(a.one/"open.jsonl")}
assert plan["checkpoint_premises"]==52419 and plan["pending_premises"]==53378
plan_id=sha(json.dumps(plan,sort_keys=True,separators=(",",":")).encode())
print("EXACT PLAN",plan_id,"prior",len(done),plan["checkpoint_premises"],"pending",len(pending),plan["pending_premises"],flush=True)
for j,part in enumerate(parts):print("PART",j,len(part),sum(size(pending[k]) for k in part),flush=True)
if a.action=="plan":
    if a.out:dump(a.out,plan)
    sys.exit(0)
def validate(key,folder):
    rows=allshards[key]
    expected="".join(r[4] for r in rows).encode()
    output=(folder/"result.txt").read_bytes()
    receipt=json.loads((folder/"receipt.json").read_text())
    assert (folder/"exit.txt").read_text().strip()=="0"
    assert receipt["input_sha256"]==sha(expected) and receipt["output_sha256"]==sha(output)
    if (folder/"input.txt").exists():assert (folder/"input.txt").read_bytes()==expected
    lines=output.decode().splitlines()
    assert len(lines)==len(rows)==receipt["groups"]
    passed=0
    for text,(seq,i,c,ms,_) in zip(lines,rows,strict=True):
        n,m,*bits=map(int,text.split());assert (n,m)==(seq,len(ms)) and len(bits)==m and all(b in (0,1) for b in bits)
        passed+=sum(bits)
    assert receipt["premises"]==size(rows) and receipt["accepted"]==passed and receipt["open"]==size(rows)-passed
    return receipt
if a.action=="run":
    assert a.out and a.binary and a.part is not None and 0<=a.part<a.parts
    a.out.mkdir(parents=True,exist_ok=False)
    binary_hash=filehash(a.binary)
    provenance={"plan_sha256":plan_id,"part":a.part,"commit":a.commit,
                "binary_sha256":binary_hash,"source_sha256":source_hash,"geometry_sha256":geometry_hash}
    dump(a.out/"provenance.json",provenance);dump(a.out/"plan.json",plan)
    def compute(key):
        rows=allshards[key];folder=a.out/key;folder.mkdir()
        inp=folder/"input.txt";out=folder/"result.txt";err=folder/"stderr.log"
        inp.write_text("".join(r[4] for r in rows))
        start=time.monotonic()
        with inp.open("rb") as fi,out.open("xb") as fo,err.open("xb") as fe:
            run=subprocess.run([str(a.binary.resolve())],stdin=fi,stdout=fo,stderr=fe)
        (folder/"exit.txt").write_text(str(run.returncode)+"\n")
        assert run.returncode==0,(key,run.returncode)
        lines=out.read_text().splitlines();assert len(lines)==len(rows)
        good=0;opened=[]
        for text,(seq,i,c,ms,_) in zip(lines,rows,strict=True):
            n,m,*bits=map(int,text.split());assert (n,m)==(seq,len(ms)) and len(bits)==m and all(b in (0,1) for b in bits)
            good+=sum(bits)
            if not all(bits):opened.append([17,i,c,[m for m,b in zip(ms,bits,strict=True) if not b]])
        (folder/"open.jsonl").write_text("".join(json.dumps(x)+"\n" for x in opened))
        rec={"groups":len(rows),"premises":size(rows),"accepted":good,"open":size(rows)-good,
             "input_sha256":filehash(inp),"output_sha256":filehash(out),"seconds":round(time.monotonic()-start,3),
             "provenance":provenance}
        dump(folder/"receipt.json",rec);assert validate(key,folder)==rec
        print("FRESH",key,good,"/",size(rows),"open",rec["open"],rec["seconds"],"s",flush=True)
        return rec
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
        records=list(pool.map(compute,parts[a.part]))
    assert len(records)==len(parts[a.part])
    print("PART COMPLETED",a.part,"tested",sum(x["premises"] for x in records),"accepted",sum(x["accepted"] for x in records),"open",sum(x["open"] for x in records),flush=True)
else:
    assert a.action=="merge" and a.results and a.out
    a.out.mkdir(parents=True,exist_ok=False)
    old_identity=json.loads((a.checkpoint/"identity.json").read_text())
    old_identity["mixed_binary_provenance"]="See prior binary map and each fresh shard receipt."
    dump(a.out/"identity.json",old_identity)
    dump(a.out/"plan.json",plan)
    receipts={}
    def preserve(key,folder):
        assert key not in receipts
        rec=validate(key,folder);receipts[key]=rec
        dst=a.out/key;shutil.copytree(folder,dst)
        inp=dst/"input.txt"
        if not inp.exists():inp.write_text("".join(r[4] for r in allshards[key]))
        assert validate(key,dst)==rec
    for key in done:preserve(key,a.checkpoint/key)
    worker_provenance=[]
    for j,keys in enumerate(parts):
        folder=a.results/f"target35-independent-part-{j}"
        prov=json.loads((folder/"provenance.json").read_text())
        assert prov["plan_sha256"]==plan_id and prov["part"]==j and prov["commit"]==a.commit
        assert prov["source_sha256"]==source_hash and prov["geometry_sha256"]==geometry_hash
        assert len(prov["binary_sha256"])==64
        assert json.loads((folder/"plan.json").read_text())==plan
        assert {d.name for d in folder.iterdir() if d.is_dir()}==set(keys)
        for key in keys:
            preserve(key,folder/key)
            assert receipts[key]["provenance"]==prov
        worker_provenance.append(prov)
    assert set(receipts)==set(allshards)
    dump(a.out/"worker-provenance.json",worker_provenance)
    summary={k:{t:sum(r[t] for key,r in receipts.items() if key.startswith(f"{k}-")) for t in ("groups","premises","accepted","open")} for k in source}
    dump(a.out/"manifest.json",{"identity":old_identity,"summary":summary,"shards":receipts,"plan":plan})
    print("FRESH DISTRIBUTED MERGE",len(pending),plan["pending_premises"],"accepted",sum(receipts[k]["accepted"] for k in pending),flush=True)
    # This gate must pass with every exact original key positively excluded.
    subprocess.run([sys.executable,str(R/"verify_unconditioned.py"),str(a.F),str(a.one),str(a.out),"--require-complete"],check=True)
    print("TARGET35 INDEPENDENT UNCONDITIONED PROFILE COVERAGE PASSED",flush=True)
