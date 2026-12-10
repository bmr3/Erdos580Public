"""Generate explicit 13970 witnesses and audit low-reference color bounds.

Exploratory Python only. Output is untrusted until Lean checks each
witness, each clique partition, and completeness of reference coverage.
No external archives are needed. Python 3.13, NetworkX 3.6.1.
"""
import argparse
import collections
import itertools as it
import json
from pathlib import Path

import networkx as nx

K = 17
N = 1 << K
MASK = N - 1
EDGES = [(0,1),(1,2),(2,3),(3,4),(4,5),(2,6),(6,7),(2,8),
         (8,9),(0,10),(10,11),(11,12),(12,13),(13,14),(10,15),(15,16)]
TREE = nx.Graph(EDGES)
CORE = TREE.subgraph([x for x in TREE if TREE.degree(x) > 1])

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b

def rot(a, s):
    return ((a << s) | (a >> (K-s))) & MASK

def reflect(a):
    return sum(1 << (K-1-i) for i in bits(a))

def generate():
    records = {h: {} for h in range(2,9)}
    for t in (0,11,15):
        omitted = {2,t}
        reserve = set(TREE.neighbors(t)) - set(CORE)
        placed = sorted((set(CORE)-omitted) | reserve)
        graph = TREE.subgraph(placed)
        A = list(CORE.neighbors(2))
        B = list(CORE.neighbors(t)) + sorted(reserve)
        assert len(A) == 4 and len(B) == 2 and not TREE.has_edge(2,t)
        for x in set(TREE)-set(placed)-omitted:
            assert TREE.degree(x) == 1
            assert next(iter(TREE.neighbors(x))) in placed
        paths = []
        for component in nx.connected_components(graph):
            sub = graph.subgraph(component)
            x = min(v for v in component if sub.degree(v) <= 1)
            p = [x]
            while len(p) < len(component):
                p.append(next(v for v in sub.neighbors(p[-1]) if v not in p))
            paths.append(p)
        paths.sort(key=lambda p: (-sum(x in B for x in p), -len(p)))
        for h in range(2,9):
            for pair in [(0,h),(h,0)]:
                fixed = dict(zip(B,pair))
                opts = []
                for p in paths:
                    choices = []
                    for start in range(K):
                        for sign in ([1] if len(p)==1 else [1,-1]):
                            mp = dict(zip(p,[(start+sign*i)%K for i in range(len(p))]))
                            if any(mp[v]!=fixed[v] for v in p if v in fixed):
                                continue
                            if any(mp[v] in pair for v in p if v not in fixed):
                                continue
                            choices.append((sum(1<<v for v in mp.values()),mp))
                    opts.append(choices)
                def visit(i,used,mp):
                    if i == len(opts):
                        mask = sum(1<<mp[x] for x in A)
                        records[h].setdefault(mask,(t,[mp[x] for x in placed]))
                        return
                    for mask,mp2 in opts[i]:
                        if not mask & used:
                            visit(i+1,used|mask,mp|mp2)
                visit(0,0,{})
    # Check every selected map on the original vertices and edges.
    for h,rows in records.items():
        for a,(t,positions) in rows.items():
            reserve = set(TREE.neighbors(t))-set(CORE)
            placed = sorted((set(CORE)-{2,t}) | reserve)
            assert len(positions)==len(placed)==len(set(positions))
            assert all(0<=v<K for v in positions)
            mp = dict(zip(placed,positions))
            assert all((mp[x]-mp[y])%K in (1,K-1)
                       for x,y in TREE.subgraph(placed).edges)
            assert set(bits(a)) == {mp[x] for x in TREE.neighbors(2)}
            assert {0,h} == {mp[x] for x in TREE.neighbors(t)}
    return records

def upward(rows):
    a = bytearray(N)
    for mask in rows:
        a[mask] = 1
    for bit in range(K):
        step = 1 << bit
        for i in range(0,N,2*step):
            for j in range(i,i+step):
                a[j+step] |= a[j]
    return a

def alpha(adj):
    best = 0
    def visit(v,k):
        nonlocal best
        if k+v.bit_count()<=best:
            return
        if not v:
            best=max(best,k)
            return
        i=max(bits(v),key=lambda j:(adj[j]&v).bit_count())
        bit=1<<i
        visit(v&~(adj[i]|bit),k+1)
        visit(v^bit,k)
    visit(MASK,0)
    return best

def forbidden_graph(A,bad):
    adj=[0]*K
    for i in range(K):
        X=rot(A,(K-i)%K)
        for h in range(2,9):
            if bad[h][X]:
                j=(i+h)%K
                adj[i]|=1<<j
                adj[j]|=1<<i
    return adj

def color_partition(adj):
    G=nx.Graph()
    G.add_nodes_from(range(K))
    G.add_edges_from((i,j) for i in range(K) for j in range(i+1,K)
                     if not (adj[i]>>j&1))
    colors=nx.coloring.greedy_color(G,strategy="saturation_largest_first")
    parts=collections.defaultdict(list)
    for v,c in colors.items():
        parts[c].append(v)
    groups=list(parts.values())
    assert sorted(v for g in groups for v in g)==list(range(K))
    assert all(adj[i]>>j&1 for g in groups for i,j in it.combinations(g,2))
    return groups

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--export",type=Path)
    args=parser.parse_args()
    records=generate()
    bad={h:upward(rows) for h,rows in records.items()}
    print("canonical witness counts", {h:len(r) for h,r in records.items()})
    full=collections.defaultdict(collections.Counter)
    orbit=collections.defaultdict(collections.Counter)
    seen=bytearray(N)
    certificates={}
    for A in range(N):
        d=A.bit_count()
        if not 8<=d<=11:
            continue
        adj=forbidden_graph(A,bad)
        value=alpha(adj)
        full[d][value]+=1
        assert value<=15-d,(A,d,value)
        if seen[A]:
            continue
        for X in (A,reflect(A)):
            for j in range(K):
                seen[rot(X,j)]=1
        groups=color_partition(adj)
        assert len(groups)<=15-d,(A,d,groups)
        orbit[d][len(groups)]+=1
        # Store an actual witness for every incompatibility inside each group.
        checks=[]
        for group in groups:
            for a,b in it.combinations(group,2):
                i,h=(a,(b-a)%K)
                if h>8:
                    i,h=b,(a-b)%K
                X=rot(A,(K-i)%K)
                req=next(r for r in records[h] if r&X==r)
                checks.append([i,h,req])
        certificates[A]={"groups":groups,"pairs":checks}
    assert sum(sum(v.values()) for v in full.values())==80444
    assert sum(sum(v.values()) for v in orbit.values())==2492
    print("labeled independence numbers",dict(full))
    print("orbit coloring counts",dict(orbit))
    print("PASS exploratory, not a kernel certificate")
    if args.export:
        args.export.write_text(json.dumps({"records":records,"certificates":certificates}))
if __name__=="__main__":
    main()
