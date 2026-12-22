"""Preserve actual completed shard results and receipts, including partial runs.

Text pieces permit exact transport via Git. No result bit is generated here.
Unpack only validated relative names into a new directory. The replay driver
reconstructs inputs and checks hashes, process exit, and every output bit.
"""
import argparse, base64, gzip, hashlib, json, pathlib
p=argparse.ArgumentParser()
p.add_argument("action",choices=("pack","unpack"))
p.add_argument("source",type=pathlib.Path)
p.add_argument("out",type=pathlib.Path)
p.add_argument("--include-inputs",action="store_true",help="include full reconstructed input rows, otherwise only their verified hashes")
a=p.parse_args()
def sha(data):return hashlib.sha256(data).hexdigest()
if a.action=="pack":
    a.out.mkdir(parents=True,exist_ok=False)
    payload={"identity.json":(a.source/"identity.json").read_text()}
    count=premises=accepted=opened=0
    for folder in sorted(a.source.iterdir()):
        if not folder.is_dir():continue
        rc=folder/"receipt.json"
        if not rc.exists():rc=folder/"accepted.json"
        if not rc.exists():continue
        # A concurrently written, not-yet-complete receipt is not accepted.
        try:m=json.loads(rc.read_text())
        except json.JSONDecodeError:continue
        data=(folder/"result.txt").read_bytes()
        assert sha(data)==m.get("output_sha256",m.get("result_sha256"))
        assert (folder/"exit.txt").read_text().strip()=="0"
        assert sha((folder/"input.txt").read_bytes())==m["input_sha256"]
        bits=[int(x) for line in data.decode().splitlines() for x in line.split()[2:]]
        assert len(bits)==m["premises"] and all(x in (0,1) for x in bits)
        assert sum(bits)==m.get("accepted",m["premises"])
        # Include raw input as well for the conditioned union checker.
        for name in (rc.name,"result.txt","exit.txt",*(["input.txt"] if a.include_inputs else [])):
            payload[f"{folder.name}/{name}"]=(folder/name).read_text()
        if (folder/"open.jsonl").exists():
            payload[f"{folder.name}/open.jsonl"]=(folder/"open.jsonl").read_text()
        count+=1;premises+=len(bits);accepted+=sum(bits);opened+=len(bits)-sum(bits)
    for name in ("manifest.json","open.jsonl"):
        if (a.source/name).exists():payload[name]=(a.source/name).read_text()
    data=gzip.compress(json.dumps(payload,sort_keys=True,separators=(",",":")).encode(),mtime=0)
    b=base64.b64encode(data).decode()
    names=[]
    for n,i in enumerate(range(0,len(b),24000)):
        name=f"part-{n:04d}.b64";names.append(name)
        (a.out/name).write_text(b[i:i+24000]+"\n")
    meta=dict(shards=count,premises=premises,accepted=accepted,open=opened,parts=names,sha256=sha(data))
    (a.out/"index.json").write_text(json.dumps(meta,sort_keys=True,indent=2)+"\n")
    print(meta["shards"],meta["premises"],meta["accepted"],meta["open"],len(names))
else:
    meta=json.loads((a.source/"index.json").read_text())
    assert meta["parts"]==[f"part-{i:04d}.b64" for i in range(len(meta["parts"]))]
    data=base64.b64decode("".join((a.source/n).read_text().strip() for n in meta["parts"]),validate=True)
    assert sha(data)==meta["sha256"]
    payload=json.loads(gzip.decompress(data))
    a.out.mkdir(parents=True,exist_ok=False)
    for name,s in payload.items():
        q=pathlib.PurePosixPath(name)
        assert not q.is_absolute() and ".." not in q.parts and len(q.parts)<=2
        dst=a.out/q;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(s)
    print("UNPACKED",meta["shards"],"completed shards; validate with replay driver")
