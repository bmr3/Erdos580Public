"""Validate downloaded Actions evidence, preserving actual old/fresh provenance."""
import argparse,hashlib,json,pathlib,subprocess,sys,zipfile
assert not sys.flags.optimize
p=argparse.ArgumentParser()
p.add_argument("F",type=pathlib.Path)
p.add_argument("one",type=pathlib.Path)
p.add_argument("prior",type=pathlib.Path)
p.add_argument("artifact",type=pathlib.Path)
p.add_argument("out",type=pathlib.Path)
p.add_argument("--sha256",required=True)
a=p.parse_args();R=pathlib.Path(__file__).resolve().parents[1]
assert hashlib.sha256(a.artifact.read_bytes()).hexdigest()==a.sha256
a.out.mkdir(parents=True,exist_ok=False)
with zipfile.ZipFile(a.artifact) as z:
    assert not z.testzip()
    names=z.namelist()
    assert len(names)==len(set(names)) and all(not pathlib.PurePosixPath(f).is_absolute() and ".." not in pathlib.PurePosixPath(f).parts for f in names)
    z.extractall(a.out)
assert (a.out/"exit.txt").read_text().strip()=="0"
assert "TARGET35 INDEPENDENT UNCONDITIONED PROFILE COVERAGE PASSED" in (a.out/"union.log").read_text().splitlines()
subprocess.run([sys.executable,str(R/"pack_reference.py"),"unpack",str(a.out/"completed"),str(a.out/"decoded")],check=True)
folder=a.out/"decoded";manifest=json.loads((folder/"manifest.json").read_text());plan=manifest["plan"]
assert plan==json.loads((R/"next/plan.json").read_text())
plan_id=hashlib.sha256(json.dumps(plan,sort_keys=True,separators=(",",":")).encode()).hexdigest()
assert plan_id=="2441c523e93934c1aefee42862b43d71f615fbfc6e98743862b6abf3061dc38c"
provenance=json.loads((a.out/"worker-provenance.json").read_text());assert len(provenance)==20
assert plan["source_sha256"]==hashlib.sha256((R/"reference_unconditional.cpp").read_bytes()).hexdigest()
assert plan["geometry_sha256"]==hashlib.sha256((a.F/"base/phase5/geom17_cpp.h").read_bytes()).hexdigest()
assert plan["checkpoint_identity_sha256"]==hashlib.sha256((a.prior/"identity.json").read_bytes()).hexdigest()
assert plan["mode1_open_sha256"]==hashlib.sha256((a.one/"open.jsonl").read_bytes()).hexdigest()
allkeys=set();old=0;fresh=0
for key in plan["checkpoint_shards"]:
    assert key not in allkeys;allkeys.add(key)
    for name in ("receipt.json","result.txt","exit.txt"):
        assert (a.prior/key/name).read_bytes()==(folder/key/name).read_bytes()
    rec=json.loads((folder/key/"receipt.json").read_text());assert rec==manifest["shards"][key]
    assert rec["accepted"]==rec["premises"];old+=rec["accepted"]
for i,part in enumerate(plan["parts"]):
    prov=provenance[i]
    assert prov["part"]==i and prov["plan_sha256"]==plan_id and prov["commit"]=="50d47dab5597cc118d77fe0b4f39b8513fa3b194"
    assert prov["source_sha256"]==plan["source_sha256"] and prov["geometry_sha256"]==plan["geometry_sha256"]
    assert len(prov["binary_sha256"])==64
    for key in part:
        assert key not in allkeys;allkeys.add(key)
        rec=json.loads((folder/key/"receipt.json").read_text());assert rec==manifest["shards"][key]
        assert rec["provenance"]==prov and rec["premises"]==rec["accepted"];fresh+=rec["accepted"]
assert allkeys==set(manifest["shards"]) and len(allkeys)==450 and old==52419 and fresh==53378
print("EXACT ACTIONS ARTIFACT, EXIT 0 AND PROVENANCE PASSED",len(allkeys),old,fresh,flush=True)
subprocess.run([sys.executable,str(R/"verify_unconditioned.py"),str(a.F),str(a.one),str(folder),"--require-complete"],check=True)
print("DOWNLOADED ARTIFACT RAW RESULT UNION RECHECK PASSED",flush=True)
