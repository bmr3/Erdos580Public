"""Independent enumeration and arithmetic screening only. Pass receipts/final_clean_16Dec/base as argument."""
import sys, csv, pathlib, networkx as nx
from functools import cache
B=pathlib.Path(sys.argv[1])
assert not sys.flags.optimize
def decode(seq):
    g=nx.Graph()
    stack=[]
    for i,d in enumerate(seq):
        assert (i==0 and d==0) or 0<d<=len(stack)
        stack=stack[:d]
        if stack: g.add_edge(stack[-1],i)
        stack.append(i)
    assert len(g)==14 and nx.is_tree(g)
    return g
def key(g):
    def rec(u,p):
        return '('+''.join(sorted(rec(v,u) for v in g[u] if v!=p))+')'
    return min(rec(u,None) for u in nx.center(g))
def bound(a,b):
    return 196-(15-a)*(15-b)
def leaf(a,b):
    return min(bound(a,b),max(bound(a-1,b),14*(a-1)+(14-a)*(b-1)))
@cache
def capacity(a,b,d,u):
    return max((14-g)*min(u,d-1)+min(g*u,14*g-max(0,g-b+1)*(15-a))
               for g in range(15) if g==0 or u>=d)
def screen(t):
    f=t.subgraph([v for v in t if t.degree(v)>1])
    branches=[v for v in t if t.degree(v)>2]
    if nx.diameter(t)<=5 or not branches or (len(branches)==1 and f.degree(branches[0])<=2):return
    cap=196-2*29
    tests=[]
    for side in nx.bipartite.sets(t):
        x=side & set(f)
        y=set(f)-side
        a,b=len(x),len(y)
        cap=min(cap,bound(len(side),b))
        r=t.subgraph(side|y)
        if min(len(side),b)>=2:
            for s,h in [(side,y),(y,side)]:
                if any(r.degree(v)==1 for v in s):cap=min(cap,leaf(len(s),len(h)))
        parents=[v for v in y if t.degree(v)>f.degree(v)]
        if min(a,b)>=2 and len(parents)==1 and f.degree(parents[0])==1:
            z=a+t.degree(parents[0])-2
            cap=min(cap,max(bound(a,b),14*z,(15-a)*z+(a-1)*(14-a)))
        tests.extend((j,b,len(side)) for j in {a,sum(f.degree(v)>1 for v in x)} if j)
    lam=max(t.degree(v)-f.degree(v) for v in f)
    top=7*(len(f)-2)-int(max(dict(f.degree()).values())<len(f)-1)
    for m in range((197-cap)//2,top+1):
        u=min(13,max(len(f)-1+lam,(15*(len(f)-2)+1)//2-m)-1)
        if all(196-2*m<=capacity(a,b,d,u) for a,b,d in tests):yield m
trees={key(t):t for t in nx.nonisomorphic_trees(14)}
layouts=[key(decode(list(map(int,line.split()[1:])))) for line in (B/'phase1/audit/all_tree_layouts.txt').open() if line.startswith('14 ')]
assert len(layouts)==len(trees)==3159 and set(layouts)==trees.keys()
print("PASS 3159 distinct tree classes")
got={(k,m) for k,t in trees.items() for m in screen(t)}
rows=[(key(decode(list(map(int,r['layout'].split())))),int(r['m'])) for r in csv.DictReader((B/'29/target41/target29.csv').open())]
assert len(rows)==len(set(rows)) and got==set(rows),(len(got),len(rows),len(got-set(rows)),len(set(rows)-got))
print("PASS",len(rows),"residual pairs; screening only")

import itertools, gzip, json, subprocess, tempfile, math
folder=B/'29/target41'
edges=list(itertools.combinations(range(14),2))
def check_proof(r):
    clauses=r['masks']
    pair=set(clauses)
    stack=[(0,r['universe'],r['proof'])]
    nodes=0
    while stack:
        chosen,free,p=stack.pop()
        nodes+=1
        for v,j in p[0]:
            assert 0<=v<91 and 0<=j<len(clauses)
            bit=1<<v
            assert free&bit and clauses[j]&~chosen==bit
            free-=bit
        arg=p[2]
        if p[1]=='f':
            assert 0<=arg<len(clauses) and not clauses[arg]&~chosen
        elif p[1]=='s':
            assert 0<=arg<91 and free&(1<<arg)
            rem=free-(1<<arg)
            stack.extend([(chosen+(1<<arg),rem,p[3]),(chosen,rem,p[4])])
        else:
            assert p[1]=='b'
            uncovered=free
            for group in arg:
                assert group>=0 and not group&~free
                uncovered &= ~group
                bits=[1<<i for i in range(91) if group>>i&1]
                assert all(x+y in pair for x,y in itertools.combinations(bits,2))
            assert not uncovered and chosen.bit_count()+len(arg)<r['m']-r['c']
    return nodes

def check_batch(r,stream):
    c=r['c']
    assert r['k']==14 and 3<=c<=14
    t=nx.convert_node_labels_to_integers(nx.Graph(r.get('edges',r.get('F'))))
    assert nx.is_tree(t)
    print(len(t),c,len(r['masks']),file=stream)
    print(*(sum(1<<w for w in t[u]) for u in t),file=stream)
    cycle=nx.cycle_graph(c)
    base=[sum(1<<v for v in cycle[u]) if u<c else 0 for u in range(14)]
    assert r['universe']==sum(1<<i for i,e in enumerate(edges) if not cycle.has_edge(*e))
    for mask in r['masks']:
        assert mask>=0 and mask&~r['universe']==0
        host=base.copy()
        while mask:
            bit=mask&-mask
            u,v=edges[bit.bit_length()-1]
            host[u]|=1<<v
            host[v]|=1<<u
            mask-=bit
        print(*host,file=stream)
    return key(t),c

bounds={}
count=nodes=certs=0
with tempfile.TemporaryFile(mode='w+') as stream:
    for name in ('core9','sweep'):
        for r in json.load(gzip.open(folder/(name+'_certificates.json.gz'))):
            nodes+=check_proof(r)
            tag=check_batch(r,stream)
            bounds[tag]=min(bounds.get(tag,92),r['m'])
            count+=len(r['masks'])
            certs+=1
    stream.seek(0)
    assert int(subprocess.check_output([sys.argv[2]],stdin=stream))==count
print('PASS',certs,'certificates',nodes,'nodes',count,'graph clauses')

@cache
def cap_cycle(c):
    # Block upper bounds under the circumference hypothesis.
    if c==14:return 91
    limit=[0]
    for w in range(1,14):
        v=w+1
        if c==3 and v>3:
            limit.append(-10000)
            continue
        e=math.comb(v,2) if v<=c else max(math.comb(c+1-a,2)+a*(v-c-1+a) for a in (2,c//2))
        limit.append(e)
    @cache
    def best(w):
        return max((limit[j]+best(w-j) for j in range(1,w+1)),default=0)
    return best(13)
path=set()
covered=set()
for k,m in got:
    t=trees[k]
    f=t.subgraph([v for v in t if t.degree(v)>1])
    q,s=divmod(14,len(f)-1)
    cutoff=q*math.comb(len(f)-1,2)+math.comb(s,2)
    if max(dict(f.degree()).values())<=2 and (m>cutoff or (m==cutoff and q==1 and s)):
        path.add((k,m))
    elif m>13 and all(m>cap_cycle(c) or bounds.get((key(f),c),92)<=m for c in range(3,15)):
        covered.add((k,m))
remaining={(key(decode(list(map(int,r['layout'].split())))),int(r['m'])) for r in csv.DictReader((folder/'remaining29.csv').open())}
print(len(path),'path',len(covered),'core',len(got-path-covered),'remaining')
assert got-path-covered==remaining
print('PASS exact residual set.')
if len(sys.argv)==4:
    work=pathlib.Path(sys.argv[3])
    profiles=set()
    for filename in ('earlier_one_14_profile_1_14','earlier_two_14_profile_2_14'):
        ledger=work/'profile_work/logs/profile_fresh'/(filename+'.jsonl')
        assert (work/'profile_work/logs'/(filename+'.exit')).read_text().strip()=='0'
        for i,c,ms,yes in map(json.loads,ledger.open()):
            assert len(ms)==len(set(ms)) and len(yes)==len(set(yes)) and set(yes)<=set(ms)
            profiles.update((i,c,m) for m in yes)
    # Verify the short-template cover's stability hypotheses independently.
    # Furedi--Kostochka--Luo--Verstraete, arXiv:1704.02866, Theorem 2.2.
    @cache
    def partitions(n,lo=1):
        return ((),) if n==0 else tuple((i,)+p for i in range(lo,n+1) for p in partitions(n-i,i))
    def h(b,c,a):
        return math.comb(c+1-a,2)+a*(b-c-1+a)
    def block_cap(b,c):
        return math.comb(b,2) if b<=c else max(h(b,c,2),h(b,c,c//2))
    short=set()
    for r in map(json.loads,(work/'alternatives/publication/short14_replay.jsonl').open()):
        c,i=r['job']
        m=r['m']
        assert c in (8,9,10)
        assert all(ii==i and cc<=c and mm>=m for ii,cc,mm in r['identities'])
        for n in range(1,14):
            for partition in partitions(n):
                sizes=[w+1 for w in partition]
                upper=sum(block_cap(b,c) for b in sizes)
                if upper<m:continue
                for b in sizes:
                    if b<=c:continue
                    need=m-upper+block_cap(b,c)
                    assert c%2==0 and c>=8
                    assert need>max(h(b,c,2),h(b,c,c//2-1),h(b,c,3))
        short.update(tuple(z) for z in r['identities'])
    assert len(short)==28
    chord=set()
    for i,c,d,ms in map(json.loads,(work/'alternatives/publication/chord14_replay.jsonl').open()):
        assert 2<=d<=c//2
        chord.update((i,c,d,m) for m in ms)
    seen=set()
    reasons={}
    from collections import Counter
    counts=Counter()
    for row in csv.DictReader((folder/'target29.csv').open()):
        i,m=int(row['index']),int(row['m'])
        tree=decode(list(map(int,row['layout'].split())))
        tkey=key(tree)
        core=tree.subgraph([v for v in tree if tree.degree(v)>1])
        for c in range(3,15):
            z=i,c,m
            assert z not in seen
            seen.add(z)
            if m>cap_cycle(c):
                why='circumference arithmetic'
            elif max(dict(core.degree()).values())<=2 and c>=len(core):
                why='core path in cycle'
            elif bounds.get((key(core),c),92)<=m or (tkey,m) in covered:
                why='independently checked core certificate'
            elif (tkey,m) in path:
                why='path edge bound'
            elif z in profiles:
                why='fresh independent profile engines'
            elif z in short:
                why='fresh short templates'
            elif c+sum(c//2 if 2*d==c else c for d in range(2,c//2+1) if (i,c,d,m) not in chord)+(14-c)*(c//2)+math.comb(14-c,2)<m:
                why='fresh chord constraints'
            else:
                raise AssertionError(('UNPROVED',z))
            counts[why]+=1
    assert len(seen)==1016*12
    print('ORDER 28 branch coverage',dict(counts))
    print('ORDER 28 FRESH COMPUTATIONAL COVERAGE PASSED',len(seen))
    print('Trusts the manuscript reductions and fresh profile/template/chord engines; not a Lean proof.')
else:
    print('Remaining pairs and mathematical reductions require separate verification.')
