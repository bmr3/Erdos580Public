"""Mutate copies only; exit nonzero if any invalid checkpoint is accepted."""
import json,pathlib,subprocess,sys,tempfile
assert not sys.flags.optimize
root=pathlib.Path(sys.argv[1]).resolve()
f=root/'final_clean_16Dec'
lines=(f/'fresh_selected.jsonl').read_text().splitlines(keepends=True)
assert len(lines)==44176
cmd=[sys.executable,str(root/'frozen/replay_selected_final.py'),str(f/'base'),str(f/'hypergraph_fresh')]
with tempfile.TemporaryDirectory() as td:
    for name,data in [
        ('missing',lines[:-1]),
        ('duplicate',lines+[lines[0]]),
        ('broken-positive',[json.dumps(json.loads(lines[0])[:-1]+[[]])+'\n']+lines[1:]),
        ('wrong-density',[json.dumps(json.loads(lines[0])[:4]+[[0],[0]])+'\n']+lines[1:]),
    ]:
        q=pathlib.Path(td)/name;q.write_text(''.join(data))
        r=subprocess.run(cmd+[str(q),'--check'],capture_output=True,text=True)
        assert r.returncode!=0,(name,r.stdout)
        print('PASS rejected',name,'exit',r.returncode,flush=True)
