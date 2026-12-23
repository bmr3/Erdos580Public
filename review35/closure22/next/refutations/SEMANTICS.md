# Split certificate semantics, independent of the original search

Fix a normalized hypothetical counterexample with high graph H, prescribed
longest cycle C, fixed density m, core F, and low set S of order k=17.
Let U be all optional high-graph edges outside the cycle. Each forbidden
clause is a subset of U that cannot occur in a valid completion. Its
soundness is a separate proof obligation: either an explicit core/cycle
witness, a marked independent omitted-set witness, or an exact discharged
conditional profile premise. The original full replay checks these
sources; the independent profile supplement rechecks the conditional
premises. The following local inference check does not replace that source
audit or independently generate all of those witnesses.

A state (A,P) represents completions A union Q with Q a subset of P, with
all other optional edges rejected. A forbidden clause of cardinality one
deletes its edge initially. A pair {u,v} of available edges is incompatible
whenever a previously justified clause D is contained in A union {u,v}.
Such a pair cannot occur in a valid completion. Splitting at e in P
creates the no-e child and the e child. In the latter, every edge already
incompatible with e can be deleted. No other available edge is discarded
by the split. Pair conflicts persist with growing A; the only newly
activated reasons are clauses of size three whose third member is e and
clauses of size four whose other two members are e and a previously
selected member of A (unit and binary clauses are treated at the root).
Restricting updates to pairs still in P is safe. Therefore every valid
completion extends at least one child, and every checked local
contradiction eliminates its corresponding state.

At a counting leaf the checker verifies that the groups G1,...,Gr
partition P and that each group is a clique of the current conflict
relation. A completion can select at most one edge in each group. For
any subset M of the optional-edge universe,

    |(A union Q) intersect M| <= |A intersect M| + #{j : Gj intersects M}.

This is a simultaneous upper bound for arbitrary M, not an equality
assumption or a weak matching-count heuristic. It directly proves the
cardinality terminal b, the induced minimum-degree bound, and the seven
category-union caps in the geometry terminal g. The necessary geometry
triples are regenerated from the checked geometry table, density,
induced-subgraph edge bounds and circumference. If no allowed triple
survives all lower and upper bounds, there is no completion.

The symmetry terminal y uses only the representative convention at the
root employed by the relevant certificates: cycle vertex zero has
maximum chord degree and the exterior vertices are ordered by
nonincreasing cycle-neighbor count. For each vertex, the same group
bound caps its appropriate degree. A maximum chord degree at zero
caps all other chord degrees; the sum divided by two caps the total
number of chords. Each exterior vertex's upper bound is further capped
by every preceding upper bound in the exterior order. The sum caps the
crossing edge count. If a selected lower bound exceeds these upper
bounds, or every necessary triple violates the resulting totals, the
state is impossible. Rotation and permutation of the exterior vertices
give a representative with these conventions before any optional edge
is fixed.

The e and c terminals check an injective core-embedding or an actual
cycle of length exceeding c in the graph consisting of C and A. These
contradictions are monotone under adding further edges, by the core
leaf-extension lemma or by the definition of the longest cycle.

For h and j terminals in the last-small family, the mapped high part of
the core is injective, all retained core edges are present, omitted
vertices are unmarked and independent, and their retained neighbors
have distinct high images when distinct vertices are involved.
A high vertex u has exactly k-d_H(u) neighbors in S. For a set of
retained images, the intersection of their low neighborhoods has size
at least k minus the sum of their high degrees (the union bound on
complements in S). The group formula gives a degree upper bound for
each retained image, including at most the remaining total number of
optional edges, so the corresponding intersection lower bounds are
sound. If the ordered lower bounds are at least 1,2,...,r, choose
distinct low representatives in that order: at stage j fewer than j
low vertices have been used. The omitted vertices have no original
leaves and no mutual edge, so these choices embed the core; the other
leaves extend at high vertices. This proves the h terminal.

For j there is exactly one unmarked omitted core vertex of degree two.
The same representative degree bounds refine the two high-degree
upper bounds. To bound their sum jointly, selected edges incident to
either image contribute their actual multiplicities. Each additional
selected optional edge incident to their union contributes at most one
except for the single possible common edge, which contributes two.
At most one extra unit is therefore needed when that common edge is
still available and the remaining edge budget is positive. The minimum
of this joint bound and the sum of separate upper bounds is valid. If
the sum is strictly less than k, their low neighborhoods intersect,
giving the missing core image and a complete tree embedding.

For the two last-small certificates, the extra condition y>=4 follows
from the written small-cut proof in Section 7. A third, direct
center-and-arms enumeration checks every 12-edge seven-vertex graph
contains the six-vertex half-tree B: 293,930 tests, zero failures.
There are 42 B-free 11-edge hosts among 352,716, so ex(7,B)=11 by
monotonicity. This fresh test uses neither of the two original C programs.

The independent proof-tree traversal uses a different iterative stack
and explicit bitmask conflict-reason indexes. It reconstructs the
optional-edge universe, the core (including the marked shape where
required), the geometry triples, every split and every leaf. Acceptance
of a proof tree is conditional only on the soundness of its explicit
forbidden clauses and the named mathematical reductions, not on a SAT
solver's reported UNSAT or the original engine's result bits.
