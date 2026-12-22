"""Check exact reference-result identities against the selected job inputs."""
import json
import sys
from pathlib import Path
assert not sys.flags.optimize
assert len(sys.argv)==3, "usage: verify_reference_domain.py CHECKPOINT EVIDENCE"
f=Path(sys.argv[1]); P=Path(sys.argv[2])
def key(i,c,e,mode):return i,c,tuple(map(tuple,e)),mode
allkeys={}
for i,c,e,mode,ms,_ in map(json.loads,f.open()):
    k=key(i,c,e,mode)
    assert k not in allkeys and len(ms)==len(set(ms))
    allkeys[k]=tuple(ms)
assert len(allkeys)==44176 and sum(map(len,allkeys.values()))==225953
def check(name,expected_output):
    seen={}
    for r in map(json.loads,(P/name).open()):
        k=key(*r['key'])
        assert k not in seen and allkeys[k]==tuple(r['ms'])
        assert r['returncode']==0 and r['result']==[expected_output]*len(r['ms'])
        seen[k]=tuple(r['ms'])
    return seen
two=check('reference-two.jsonl',1)
assert two=={k:v for k,v in allkeys.items() if k[-1]==2}
assert len(two)==56 and sum(map(len,two.values()))==135
for i in [10142,14504]:
    k=key(i,11,[[11,12]],2);assert two[k]==(63,64)
print('PASS exact complete conditioned mode-2 key set: 56 groups, 135 premises; both cached jobs covered')
one=check('reference-one.jsonl',1)
assert len(one)==20 and sum(map(len,one.values()))==48 and all(k[-1]==1 for k in one)
print('PASS mode-1 sample: 20 groups, 48 premises')
controls=check('negative-control.jsonl',0)
assert all(k in two for k in controls) and len(controls)==4 and sum(map(len,controls.values()))==22
print('PASS changed-mode non-exclusion controls: 4 groups, 22 premises')
