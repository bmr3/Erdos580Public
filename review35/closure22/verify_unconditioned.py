"""Reconstruct inputs, verify raw output, and compute exact union of accepted branches."""
import argparse, hashlib, json, pathlib, sys, collections
from profile_domain import build,line
assert not sys.flags.optimize
p=argparse.ArgumentParser()
p.add_argument("F",type=pathlib.Path)
p.add_argument("one",type=pathlib.Path)
p.add_argument("two",type=pathlib.Path,nargs="?")
p.add_argument("--second-chunk",type=int,default=32)
p.add_argument("--require-complete",action="store_true")
a=p.parse_args()
source=build(a.F)
def sha(data):return hashlib.sha256(data).hexdigest()
def verify(folder,mode,chunk,selected=None):
    opened={};confirmed=set();processed=set();counts=collections.defaultdict(collections.Counter)
    identity=json.loads((folder/"identity.json").read_text())
    assert identity["mode"]==mode
    assert identity["total"]==(506202 if mode==1 else sum(map(len,selected.values())))
    expected_folders=set()
    for k,(layouts,grouped) in source.items():
        rows=[]
        for (i,c),ms in grouped.items():
            if selected is not None:
                if (k,i,c) not in selected:continue
                ms=selected[k,i,c]
            rows.append((len(rows),i,c,ms,line(k,len(rows),layouts[i],c,ms,mode)))
        for off in range(0,len(rows),chunk):
            shard=folder/f"{k}-{off//chunk:04d}"
            expected_folders.add(shard.name)
            if not (shard/"receipt.json").exists():
                assert mode==2 and not a.require_complete
                continue
            r=json.loads((shard/"receipt.json").read_text())
            data=rows[off:off+chunk]
            assert sha("".join(row[4] for row in data).encode())==r["input_sha256"]
            assert (shard/"exit.txt").read_text().strip()=="0"
            output=(shard/"result.txt").read_bytes()
            assert sha(output)==r["output_sha256"]
            lines=output.decode().splitlines()
            assert len(lines)==len(data)==r["groups"]
            n=yes=0
            for out,(seq,i,c,ms,_) in zip(lines,data,strict=True):
                s,l,*bits=map(int,out.split())
                assert (s,l)==(seq,len(ms)) and len(bits)==l and all(b in (0,1) for b in bits)
                for m,b in zip(ms,bits,strict=True):
                    z=(k,i,c,m);assert z not in processed;processed.add(z)
                    if b:confirmed.add(z)
                    else:opened.setdefault((k,i,c),[]).append(m)
                    counts[k]["tested"]+=1;counts[k]["accepted"]+=b
                    n+=1;yes+=b
            assert (n,yes,n-yes)==(r["premises"],r["accepted"],r["open"])
    assert {d.name for d in folder.iterdir() if d.is_dir() and (d/"receipt.json").exists()}<=expected_folders
    if mode==1:
        assert len(processed)==506202 and len(confirmed)==400405
        assert len(processed)-len(confirmed)==105797
        supplied={(k,i,c):ms for k,i,c,ms in map(json.loads,(folder/"open.jsonl").open())}
        assert supplied==opened
    print("PASS mode",mode,"tested",len(processed),"accepted",len(confirmed),"open",len(processed)-len(confirmed),flush=True)
    for k in sorted(counts):print("ORDER",k,dict(counts[k]),flush=True)
    return confirmed,processed,opened
one,domain,open_one=verify(a.one,1,250)
if a.two:
    two,tested,open_two=verify(a.two,2,a.second_chunk,open_one)
    assert not one.intersection(tested) and tested<=domain
    one|=two
    print("MODE-2 unresolved tested",len(tested)-len(two),"; not yet tested",len(domain)-400405-len(tested))
print("INDEPENDENT UNCONDITIONED UNION",len(one),"of",len(domain),"; remaining",len(domain-one))
if a.require_complete:assert one==domain
