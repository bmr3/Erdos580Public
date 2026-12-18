"""Orchestrate the existing order-16 general-template motor for its 25 assigned
identities only. The reference file supplies the domain, not a witness result.
Usage: python replay_general16_selected.py BASE REFERENCE_JSONL NEW_OUTPUT_JSONL
"""
import collections
import importlib
import json
import pathlib
import sys

assert not sys.flags.optimize
base, reference, output = map(lambda s: pathlib.Path(s).resolve(), sys.argv[1:])
module = base / 'audit/k16'
sys.path.insert(0, str(module))
sys.argv = [str(module/'replay_general_templates.py'), str(base/'33/target33')]
engine = importlib.import_module('replay_general_templates')
expected = collections.defaultdict(set)
for c,m,ids,*_ in map(json.loads,reference.open()):
    for i in ids:
        assert i not in expected[c,m] and i in engine.keys[c,m]
        expected[c,m].add(i)
assert sum(map(len,expected.values())) == 25
done = collections.defaultdict(set)
if output.exists():
    for c,m,ids,*_ in map(json.loads,output.open()):
        for i in ids:
            assert i in expected[c,m] and i not in done[c,m]
            done[c,m].add(i)
with output.open('a',buffering=1) as out:
    for (c,m),ids in sorted(expected.items()):
        pending=ids-done[c,m]
        if not pending:
            continue
        gs=engine.cover(c,m)
        assert gs
        engine.GLOB=[tuple(sum(1<<w for w in g[v]) for v in range(engine.K)) for g in gs]
        engine.CIRC=c
        engine.DENS=m
        groups=collections.defaultdict(list)
        for i in sorted(pending):
            groups[engine.core(engine.rows[i,m])].append(i)
        for core, group in groups.items():
            rr,n,stats,fail=engine.do((core,group))
            assert rr==group and not fail,(c,m,group,fail)
            out.write(json.dumps([c,m,rr,len(gs),n,stats])+'\n')
            done[c,m].update(rr)
            print('PASS',c,m,rr,n,flush=True)
assert dict(done)==dict(expected)
print('PASS all 25 selected order-16 general-template identities',flush=True)
