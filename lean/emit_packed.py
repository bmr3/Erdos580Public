"""Generate compact Lean inputs from the archived 84 refutations."""
import gzip,hashlib,itertools,json
from pathlib import Path
def elems(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b
def chunk(rows):
    chunks=[];current=[];size=0
    for row in rows:
        line=' '.join(map(str,row))
        if current and size+len(line)>16000:
            chunks.append('\n'.join(current));current=[];size=0
        current.append(line);size+=len(line)+1
    if current:chunks.append('\n'.join(current))
    return '['+',\n'.join(json.dumps(c) for c in chunks)+']'
def emit(rec,out):
    i,c,m,C,U,p=(rec[k] for k in ('i','c','m','C','U','proof'))
    used=set();groups=set();pairs={tuple(v):j for j,v in enumerate(C) if len(v)==2}
    def visit(n):
        _,units,node=n;used.update(j for _,j in units)
        tag,*v=node
        if tag=='f':used.add(v[0])
        elif tag=='b':
            for g in v[0]:
                groups.add(g);used.update(pairs[xy] for xy in itertools.combinations(elems(g),2))
        elif tag=='s':visit(v[1]);visit(v[2])
        else:raise ValueError(tag)
    visit(p)
    used=sorted(used);groups=sorted(groups)
    ci={j:k for k,j in enumerate(used)};gi={g:k for k,g in enumerate(groups)}
    rows=[]
    def write(n):
        _,units,node=n;tag,*v=node
        if tag=='f':rows.append([0,ci[v[0]]])
        elif tag=='b':rows.append([1]+[gi[g] for g in v[0]])
        elif tag=='s':write(v[1]);write(v[2]);rows.append([3,v[0]])
        for x,j in reversed(units):rows.append([2,x,ci[j]])
    write(p)
    stack=[]
    for op,*v in rows:
        if op==0:stack.append(('f',used[v[0]]))
        elif op==1:stack.append(('b',[groups[g] for g in v]))
        elif op==2:stack.append(('d',v[0],used[v[1]],stack.pop()))
        elif op==3:
            no=stack.pop();yes=stack.pop();stack.append(('s',v[0],yes,no))
    def normalized(n):
        _,units,node=n;t,*v=node
        if t=='f':z=('f',v[0])
        elif t=='b':z=('b',v[0])
        else:z=('s',v[0],normalized(v[1]),normalized(v[2]))
        for x,j in reversed(units):z=('d',x,j,z)
        return z
    if len(stack)!=1 or stack[0]!=normalized(p):raise ValueError('packed roundtrip mismatch')
    ns=f'Case_{i}_{c}'
    s=f'''import Erdos580.Packed
open Erdos580.Refutation
namespace {ns}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warningAsError true
def clauseData : List String := {chunk([[0]+C[j] for j in used])}
def groupData : List String := {chunk([[0]+list(elems(g)) for g in groups]) if groups else '["0"]'}
def program : List String := {chunk(rows)}
def cs : Array (Finset Nat) := (readSets clauseData).getD #[]
def gs : Array (Finset Nat) := (readSets groupData).getD #[]
def edgeUniverse : Finset Nat := ({U} : List Nat).toFinset
theorem tables_ok : (readSets clauseData).isSome && (readSets groupData).isSome = true := by native_decide
theorem check_ok : checkedPacked cs gs edgeUniverse {m-c} program = true := by native_decide
theorem no_solution (X : Finset Nat) (hX : X ⊆ edgeUniverse)
    (hsize : {m-c} ≤ X.card) (havoid : Avoid cs.toList X) : False :=
  packed_unsat cs gs edgeUniverse {m-c} program check_ok X hX hsize havoid
#print axioms no_solution
end {ns}
'''
    (out/f'{ns}.lean').write_text(s)
def main():
    with gzip.open('../certificates26.json.gz','rt') as f:records=json.load(f)
    h=hashlib.sha256(json.dumps(records,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    if h!='a52e208dfcc95aed0ad7bfd2f6e4a4775553263144f48235e123696defbc3bac' or len(records)!=84:raise ValueError('bundle mismatch')
    out=Path('Generated');out.mkdir(exist_ok=True)
    for rec in records:emit(rec,out)
    print('Generated 84 packed inputs; Python roundtrip verified')
if __name__=='__main__':main()
