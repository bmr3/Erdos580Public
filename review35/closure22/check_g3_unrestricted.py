"""Arithmetic audit of G3 exclusion without any independence premise on B.

Only inputs: selected branch inventory (to define the batch domain), the
published Kopylov and stability thresholds, and the elementary separator
lemma in G3_UNRESTRICTED.md. No witness outcomes or saved threshold tables.
"""
import csv, functools, itertools, json, math, pathlib, sys
assert not sys.flags.optimize
assert len(sys.argv)==2
k=17
source=pathlib.Path(sys.argv[1])
batches={}
for row in csv.DictReader(source.open()):
    for c,route in json.loads(row["branches"]).items():
        if "stability" in route or "host products" in route:
            key=(int(c),int(row["m"]))
            identities=batches.setdefault(key,set())
            tree=int(row["index"])
            assert tree not in identities
            identities.add(tree)
assert len(batches)==30 and sum(map(len,batches.values()))==1588
def h(n,q,a): return math.comb(q-a,2)+a*(n-q+a)
def cap(n,c):
    if n<=c:return math.comb(n,2)
    return max(h(n,c+1,2),h(n,c+1,c//2))
# Enumerate multiset block-order excesses directly via multiplicities.
def block_multisets(budget, first=2):
    yield ()
    for n in range(first,budget+2):
        for rest in block_multisets(budget-(n-1),n):
            yield (n,)+rest
all_options=set()
for (c,m),ids in sorted(batches.items()):
    for ns in block_multisets(k-1):
        total=sum(cap(n,c) for n in ns)
        if total<m:continue
        for b in ns:
            if b>c:
                d=m-total+cap(b,c)
                assert b>=c+1>=9 and d<=cap(b,c)
                all_options.add((c,m,b,d))
assert len(all_options)==53
classification={"odd":0,"even":0,"closure":0}
number=0;simple=0;ham=0
need_ham=[]
for c,m,b,d in sorted(all_options):
    q=c+1;t=c//2
    threshold=max(h(b,q,t-1),h(b,q,3))
    if d<=threshold:classification["closure"]+=1;continue
    if q%2:classification["odd"]+=1;continue
    classification["even"]+=1
    g4=3+3*(b-3)+(b-3)//2 if q==10 else -1
    assert d>g4,(c,m,b,d,g4)
    records=[]
    for j in range(4,b-t+1):
        p=b-j
        upper=cap(p,c)+3*j-2
        if upper<d:
            records.append((j,"cap",upper));simple+=1
        else:
            # Remaining vertices P have order p=c and at most hmiss nonedges.
            # Hamilton-connectedness + one path through J contradicts c.
            hmiss=math.comb(p,2)-(d-(3*j-2))
            assert p==c and 0<=hmiss<=p-4,(c,m,b,d,j,p,hmiss)
            records.append((j,"Hamilton",hmiss));ham+=1
            need_ham.append((c,m,b,d,j,hmiss))
        number+=1
    print("PASS", (c,m,b,d), "G4 cap",g4,"G3",records)
assert classification=={"odd":36,"even":16,"closure":1}
# The counts are derived from the inventory above, not replacements for identity checks.
print("PASS exact stability batch domain:",len(batches),"batches",sum(map(len,batches.values())),"branches",len(all_options),"large-block requirements",classification)
print("G3 cases:",number,"simple cap:",simple,"Hamilton-connected:",ham)
print("Hamilton subcases (c,m,b,d,j,missing ceiling):",need_ham)
print("G3 UNRESTRICTED-B EXCLUSION PASSED")
