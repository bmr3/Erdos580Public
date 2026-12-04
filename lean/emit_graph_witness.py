"""Attach actual embedding witnesses to every USED graph clause.

The input certificate data and proof trees are unchanged. Lean independently
checks the witnesses against the packed clause tables.
"""
import gzip, json, itertools as I
from pathlib import Path
import networkx as nx
from emit_packed import elems, chunk

N=13
ID={e:i+1 for i,e in enumerate(I.combinations(range(N),2))}
def edge(u,v):return tuple(sorted((u,v)))

def used_indices(rec):
    C=rec['C'];used=set();pairs={tuple(v):j for j,v in enumerate(C) if len(v)==2}
    def visit(n):
        _,units,node=n;used.update(j for _,j in units)
        tag,*v=node
        if tag=='f':used.add(v[0])
        elif tag=='b':
            for g in v[0]:used.update(pairs[xy] for xy in I.combinations(elems(g),2))
        elif tag=='s':visit(v[1]);visit(v[2])
        else:raise ValueError(tag)
    visit(rec['proof'])
    return sorted(used)

def witnesses(rec, used):
    c=rec['c'];F=nx.Graph(rec['F']); vertices=sorted(F)
    relabel={v:i for i,v in enumerate(vertices)}
    core=[(relabel[u],relabel[v]) for u,v in F.edges]
    cyc={edge(i,(i+1)%c) for i in range(c)}
    fixed=sorted(ID[e] for e in cyc)
    wanted={tuple(rec['C'][j]) for j in used}
    got={}
    def offer(cl,row):
        if cl in wanted and cl not in got:got[cl]=row
    for u,v in I.combinations(F,2):
        path=nx.shortest_path(F,u,v)
        if len(path)<5 or len(path)>c:continue
        rest=[w for w in F if w not in path]
        for i in range(c):
            for d in (1,-1):
                mp=dict(zip(path,[(i+d*j)%c for j in range(len(path))]))
                avail=set(range(N))-set(mp.values())
                for other in I.permutations(sorted(avail),len(rest)):
                    mp.update(zip(rest,other))
                    cl=tuple(sorted(ID[edge(mp[a],mp[b])] for a,b in F.edges if edge(mp[a],mp[b]) not in cyc))
                    offer(cl,[0]+[mp[v] for v in vertices])
    for r in range(1,N-c+1):
        for mids in I.permutations(range(c,N),r):
            for i,j in I.combinations(range(c),2):
                if min(j-i,c-j+i)>=r+1:continue
                pth=(i,)+mids+(j,)
                direction=1 if j-i<=c-j+i else -1
                arc=[j]
                while arc[-1]!=i:arc.append((arc[-1]+direction)%c)
                ring=list(pth)+arc[1:-1]
                assert len(ring)>c and len(set(ring))==len(ring)
                cl=tuple(sorted(ID[edge(a,b)] for a,b in zip(pth,pth[1:])))
                offer(cl,[1]+ring)
    if set(got)!=wanted:raise ValueError(f"missing witnesses: {wanted-set(got)}")
    rows=[got[tuple(rec['C'][j])] for j in used]
    # Independent Python validation, using full witness rather than the generator path.
    for j,row in zip(used,rows):
        tag,*xs=row
        assert len(xs)==len(set(xs)) and all(0<=v<13 for v in xs)
        required=core if tag==0 else [(i,(i+1)%len(xs)) for i in range(len(xs))]
        assert (tag==0 and len(xs)==9) or (tag==1 and len(xs)>c)
        assert {ID[edge(xs[a],xs[b])] for a,b in required} <= set(fixed)|set(rec['C'][j])
    return core,fixed,rows

def main():
    with gzip.open('../certificates26.json.gz','rt') as f:records=json.load(f)
    total=0
    for rec in records:
        i,c,m=(rec[k] for k in ('i','c','m'))
        used=used_indices(rec)
        core,fixed,rows=witnesses(rec,used)
        total+=len(rows)
        name=f'Case_{i}_{c}'
        path=Path('Generated')/(name+'.lean')
        src=path.read_text()
        src=src.replace('import Erdos580.Packed\n','import Erdos580.Packed\nimport Erdos580.GraphConnection\nimport Erdos580.GraphEncoding\nimport Erdos580.CycleRelabel\n')
        marker=f'end {name}\n'
        assert src.count(marker)==1
        pairstr='['+', '.join(f'({a},{b})' for a,b in core)+']'
        extra=f'''
open Erdos580.GraphConnection
def coreEdges : List (Nat × Nat) := {pairstr}
def fixedEdges : Finset Nat := ({fixed} : List Nat).toFinset
def witnessData : List String := {chunk(rows)}
def witnessRows : List (List Nat) := (readRows witnessData).getD []
theorem witness_parse_ok : (readRows witnessData).isSome = true := by native_decide
theorem witness_ok : checkRows coreEdges {c} fixedEdges cs.toList witnessRows = true := by native_decide
theorem no_graph (G : SimpleGraph (Fin 13)) (X : Finset Nat)
    (hX : X ⊆ edgeUniverse) (hsize : {m-c} ≤ X.card)
    (hs : Supports G fixedEdges X) (ha : Absent G coreEdges {c}) : False :=
  no_solution X hX hsize (rows_avoid G coreEdges {c} fixedEdges X cs.toList witnessRows witness_ok hs ha)
theorem fixed_size : fixedEdges.card = {c} := by native_decide
theorem universe_eq : edgeUniverse = allCodes \\ fixedEdges := by native_decide
theorem no_labeled_graph (G : SimpleGraph (Fin 13))
    (hm : {m} ≤ Erdos580.edgeCount G) (hfix : HasFixed G fixedEdges)
    (ha : Absent G coreEdges {c}) : False :=
  no_labeled_graph_of_certificate G coreEdges {c} {m} fixedEdges edgeUniverse
    universe_eq fixed_size (no_graph G) hm hfix ha
#print axioms witness_ok
#print axioms no_graph
#print axioms no_labeled_graph
theorem fixed_complete : FixedComplete {c} (by decide) fixedEdges := by native_decide
theorem no_unlabeled_graph (G : SimpleGraph (Fin 13))
    (hm : {m} ≤ Erdos580.edgeCount G) (hcycle : CycleAt G {c})
    (ha : Absent G coreEdges {c}) : False :=
  exclusion_without_labels G coreEdges {c} {m} (by decide) fixedEdges
    fixed_complete no_labeled_graph hm hcycle ha
#print axioms no_unlabeled_graph
'''
        path.write_text(src.replace(marker,extra+marker))
        print(f'{name}: {len(rows)} witnesses',flush=True)
    print(f'Graph witnesses generated and independently checked in Python: {total}',flush=True)
if __name__=='__main__':main()
