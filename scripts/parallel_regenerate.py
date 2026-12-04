"""Parallel wrapper for the original exact certificate generator.
The canonical JSON digest, not compression metadata, identifies the archive."""
import sys
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'lean'))
from regenerate_bundle import CORES, ID, nx, forbidden_sets, prove, hashlib, json, gzip

def core(task):
    i,(m,F)=task
    records=[]
    for c in range(8,14):
        fixed,clauses=forbidden_sets(nx.Graph(F),c)
        U=sorted(set(ID.values())-fixed);C=sorted(clauses)
        records.append(dict(i=i,c=c,m=m,F=F,U=U,C=C,proof=prove(U,C,m-c)))
    print('Generated core',i,flush=True)
    return records

if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=5) as p:
        records=[r for batch in p.map(core,enumerate(CORES,1)) for r in batch]
    assert len(records)==84
    h=hashlib.sha256(json.dumps(records,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    print('Canonical JSON SHA256',h,flush=True)
    assert h=='a52e208dfcc95aed0ad7bfd2f6e4a4775553263144f48235e123696defbc3bac'
    (ROOT/'certificates26.json.gz').write_bytes(gzip.compress(json.dumps(records,separators=(',',':')).encode(),mtime=0))
    print('PASS 84/84 regenerated; exact digest matches',flush=True)
