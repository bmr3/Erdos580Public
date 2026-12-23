# Target35: mathematical reduction audit, 22 December 2026

This is a review of the implications used by the frozen
[manuscript](../../target35/Target35_public.tex), not a new external
referee report. The theorem is unchanged: the vertex formulation through
host order 35. The original end-to-end regeneration already passed. The
new tests below independently check the inventory, screening arithmetic,
and every elementary branch. The companion
[completed independent audit](../closure22/next/FINAL_INDEPENDENT_AUDIT.md)
supplies the complete selected profile and conditioned-premise audits.
Use the [G3 replacement](../closure22/G3_UNRESTRICTED.md) for the
specialized stability paragraph of the frozen paper.

## I. Mathematical audit

Here k is the target tree order, H is the graph induced by the k
degree-k vertices L of a normalized counterexample, S is the independent
low part, F is the core after deleting all original leaves, f=|F|,
m=e(H), E=e(L,S)=k^2-2m.

| Paper location | Reviewed implication and indispensable hypothesis |
|---|---|
| §2, even/odd and smaller target orders | For 2k+1 vertices delete one vertex: at least k of the k+1 high vertices survive and have degree at least k. Find the k-vertex tree and restrict if necessary. The new even orders 28, 30, 32, 34 therefore also cover 29, 31, 33, 35. Orders through 27 use the prior result. |
| Lemma 2.1, normalization | In an edge-minimal counterexample, k+1 high vertices would force every edge to have two high degree-k endpoints, hence a K_(k+1). More high vertices allow removal of any edge. With exactly k, low-low edges are removable, and an excessive high degree allows deletion of a high-low edge. Hence exactly k high vertices of degree k and independent S. |
| Lemma 2.2, leaf extension | A missing leaf whose parent is high has a free neighbor while fewer than k vertices are used. This does not apply to low parents: reserve their leaf images first. |
| Lemma 2.3, strict density | Erdős–Sós bounds e(G) by k(k-2); equality would force degree k-2 throughout, inconsistent with degree k at L. Since H cannot contain F, 2m<=k(f-2). The screened residual core is not a star. At equality H is a union of t>=2 cliques K_(f-1); hence r+2=k-f+2>=f. A low vertex with at least r+2 neighbors meets at least two cliques. Choosing the smallest positive clique intersection leaves at least (r+2)/2 neighbors outside for the leaves at a core leaf with at most r/2 original leaves. Embedding F minus that vertex in the chosen clique and restoring the leaves contradicts absence. Thus 2k+1<=m and 2m<k(f-2). |
| Lemma 3.1, oriented peeling | The prescribed minima b,a embed a tree of part sizes a,b greedily, rooted at any appropriate vertex. Peel until one side first has a-1 or b-1 vertices. Count each edge at its first removed endpoint or as a residual edge. This gives the rectangular upper bound; if a side is too small, use the complete-bipartite bound. Removing only leaves whose parents map to L gives the two oriented inequalities. |
| Lemma 3.2, one-leaf enhancement | Peel the tree minus its chosen leaf. If a surviving second-part vertex has original degree >=a, root there and restore the leaf. Otherwise all such vertices have exactly a-1 neighbors entirely in the surviving first part. The surviving-part count is maximized by taking x=a-1 and y=k-b+1: the two slopes are 1 and a-k. This is the exact upper bound stated; the minimum with ordinary peeling remains safe. |
| Lemma 3.3, exceptional parent | Requires both parts >=2, exactly one marked parent w in the second part, d_F(w)=1. In a survivor, a good vertex in the second part allows restoration of all leaves at w. Root F-w at any survivor x in the first part; d_H(x)>=a or a good neighbor outside the survivor would also restore w. Thus no good vertex meets the first survivor, at most a-1 good vertices exist, each has degree <=k-a. Maximizing the affine edge cap at the two endpoints proves the stated bound. |
| Lemma 4.1 and good-vertex tests | In H+s, the Erdős–Sós threshold including equality is sufficient because s has degree >f-2. The simultaneous threshold f-1+lambda reserves every original leaf of a possible low image. In the good subgraph, threshold a+t supplies at least t unused high neighbors after embedding a high core images; distribute the t leaf slots injectively before high-parent restoration. In the second reduced-tree test the retained threshold a+t is essential: deleting all first-part leaves does not reduce the eventual number of high images to a'. The rectangular peeling cap then applies for each possible number g of good vertices. |
| Lemma 5.1, marked extension | Deleted core vertices must be independent, their low images distinct, and all reserved original leaf slots disjoint from each other and from retained core images. For unmarked independent omissions, the complement-union bound k minus the sum of high internal degrees gives a lower bound on common low neighbors. Sorted lower bounds b_i>=i suffice for greedy distinct representatives. |
| §5, profile recurrences | The equalities E_C=kc-2x-y and E_R=k(k-c)-2z-y follow by degree summation. Every actual low neighborhood avoids upward-closed witnessed masks. Summing its profiles yields a necessary convex-envelope condition, or the exact maximum second-coordinate sum for a given first-coordinate sum via induction in the integer DP. For the two-mask case fix an actual maximum-degree low vertex, enumerate its mask, and apply the partner restrictions to the other k-1 distinct vertices. These are relaxations, not assertions that every surviving tuple is realizable. Strict exclusion is sound. All selected unconditioned and conditioned profile identities also passed the independent reference engine. |
| Lemma 5.2, cycle geometry | A vertex of L outside C meeting consecutive cycle vertices extends C by one; an adjacent exterior pair meeting distinct cycle vertices at cyclic distance one or two extends C using the three-edge detour. A chord giving a spanning path between two neighbors of an exterior vertex likewise extends it. Use the largest exterior cycle degree for the chord cap and relax simultaneous compatibility to pairwise compatibility. Thus the geometry upper caps cannot remove a realizable triple. |
| §6, clauses and split certificates | A forbidden edge set must have a positive monotone witness or a discharged exact conditional premise. Every completion takes one of the two branches of a split; a clique of incompatible optional edges contributes at most one selected edge. Weighted versions use the largest possible contribution per group. Root symmetry may rotate a maximum chord-degree vertex to zero and order exterior degrees, and any later symmetry must fix the chosen base. Induction on the split tree gives the exclusion. The companion independent semantics audit rechecks all 153 trees and their 1,113,661 nodes; it does not independently regenerate every clause source. |
| §6, Kopylov / path-core elementary branches | A path core fits into the prescribed cycle as soon as c>=f (containment need not be induced). Each block either has b<=c and the clique cap, or b>c with c>=4 and Kopylov's bound. For c=3 there are only bridges and triangles, since a 2-connected block strictly larger than a triangle supplies an external ear and a longer cycle. Block excess sum is at most k-1, including disconnected hosts. The new independent budget DP checks every selected elementary exclusion. |
| Lemma 6.1, block overcover | Every nontrivial block contributes at least m minus the other block caps. The actual block-cut forest can be built by disjoint union and one-vertex attachments; trying every attachment and rooted template covers it. A verified isomorphism transports future attachments. The per-block cover must be a spanning supergraph, not a claim that the template itself is admissible. |
| §6, conservative/refined stability | FKL&V 2.2 applies at q=c+1>=9, t=floor(c/2), b>=q and strict e>max(h(b,q,t-1),h(b,q,3)). For odd q the two H templates suffice; for even q, enlarging a deletion set preserves the star-forest property, so joining all star partitions to K_t covers the remaining family. At equality in Kopylov use the extremal characterization. If b=q, closure preserves both non-Hamiltonicity and 2-connectivity; its complementary edges have degree sum >=b-1 and max degree <=b-3. Exhaustive degree realizations satisfying necessary restrictions give an overcover. The refined even-q G2,G3,G4 selection uses the replacement lemma below. |
| Lemma 6.2, deletion | Each exact-density host is represented by a deletion set. Articulation roots must stay fixed under transport. In recursive exclusion by a positive witness, every counterexample must delete at least one of its required edges; deleting any others cannot impair a pure core or cycle witness or the degree-sum bound for unmarked omissions. Explore every required-edge child, memoize only completed proofs. If a search returns no witness or exhausts a budget, it cannot certify exclusion. |
| §6, special partitions | A longest exterior path has p vertices, so z<=floor(q_R(p-1)/2); the maximum exterior cycle degree n0 gives n0<=y<=q_R*n0. Path reversal and exterior permutation exhaust locations of a distinguished vertex. Dihedral or reflection orbits cover independent cycle masks or the chosen chord neighborhood. The chord-star bound follows from degree averaging. The independent partition audit expands all 71,335 labelled configurations and confirms the exact representatives/premises. |
| §6, packing at f=c=12 | For x>55 the complement on 12 vertices has at most ten edges and hence max degree <=10. The nonstar 12-vertex core has max degree <=10 and 11 edges. The combined count <=21=2*12-3; no Bollobás–Eldridge exceptional pair has order 12. Packing therefore implies containment of F, so x<=55 in the three named branches. |
| §7, last two branches | The independently checked structure consists of two six-vertex halves attached to an unmarked degree-two core vertex, with interchangeable root choices. For y<=3, x>=36 and z>=12. The direct half-tree check proves ex(7,B)=11. Removing two cycle vertices can leave at most one cross-incident vertex; at least 19 edges remain, more than the Erdős–Sós bound 16 for B on 8 vertices. A root in the cycle half avoids the cross-incident vertex; a root in R avoids any vertex with cross degree >=2. The respective upper degrees 9 and 7 sum to <17, so the common low neighbor exists and all original leaves can be restored. For y>=4 use the split certificates. |

### G3 and the original code condition

The published definition of G3 does **not** specify independence of B.
Do not assume it. The replacement in
[G3_UNRESTRICTED.md](../closure22/G3_UNRESTRICTED.md) uses the actual
two-vertex separator and the fact that the exterior has at least two
nontrivial star components. Compressing each excursion through the
exterior to the separator edge gives a 2-connected graph on P=A union B
with circumference at most c. The upper bound is U(b-j,c)+3j-2.
For the remaining dense cases p=c, an auxiliary vertex attached to the
separator endpoints and the elementary Ore closure step yield a spanning
path between those endpoints; together with the exterior path it would
give a longer cycle. All 129 subobligations pass this independent
criterion (116 by the edge bound, 13 by the spanning-path argument).
This makes the original refined template selection sound *without* the
specialized Case 3.1 independence derivation.

The printed G2 family has a nonempty B, with all remaining vertices
attached to one a in A and one b in B. The refined template loop includes
every nonempty B with nonempty exterior. When the exterior is empty it
is simply K_t joined to an independent set, already a subgraph of
H(b,q,t). If that H template is filtered by density, the G2 subgraph
also cannot meet the required density. G4 occurs only at q=10: singleton
stars contribute at most 3 edges, two-vertex stars at most 7, and larger
stars of size s at most 3s, giving 3+3(b-3)+floor((b-3)/2). The selected
threshold audit excludes all relevant G4 requirements.

## II. Literature hypotheses checked

* [Riordan–Scott, arXiv:2609.15893v3](https://arxiv.org/pdf/2609.15893v3),
  Conjecture 1 as proved in the note, and Theorem 2 (the equality characterization is necessary): for a tree
  of k vertices, average degree greater than k-2 suffices. At equality a
  nonstar-free graph is a union of K_(k-1); for the star it is (k-2)-regular.
* [Piguet–Stein, arXiv:0712.3382](https://arxiv.org/pdf/0712.3382),
  the diameter-at-most-five result. Their target size is measured in
  edges; a k-vertex tree has k-1 edges, within the host threshold k.
* [Bazgan–Li–Woźniak, Corollary 9](https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf):
  the path with leaves attached to one vertex. The classifier's condition
  is at most one vertex of degree >2, and at most two nonleaf neighbors
  of that vertex. This is exactly the path-with-extra-leaves class
  (paths included); paths or the attached leaf set can be enlarged by
  one edge to use the theorem at threshold k.
* [Füredi–Kostochka–Luo–Verstraëte, arXiv:1704.02866](https://arxiv.org/pdf/1704.02866),
  Kopylov's bound/extremal characterization and Theorems 2.2, 2.3,
  including the printed G2/G3/G4 definitions. The new G3 proof needs no
  additional structural strengthening from the preceding paper.
* [Bollobás–Eldridge](https://www.sciencedirect.com/science/article/pii/0095895678900308),
  Theorem 1, and the explicit seven exceptions in
  [the packing theorem restatement, Theorem 1.3.3](https://www.ideals.illinois.edu/items/102347/bitstreams/326063/data.pdf).
  The hypotheses and orders suit the particular 12-vertex application.

The external theorems are mathematical dependencies; this audit verifies
their statements and applications, not new proofs of every cited paper.

## III. New executable evidence

The inventory checker is independent C++ code: find the center(s) by
leaf stripping, encode rooted subtrees by sorted child encodings, and
compare the exact unlabelled tree sets at every successive order. A tree
has a leaf and removing that leaf leaves a tree, so induction from the
singleton proves complete enumeration; the center encoding detects all
duplicates. It checked **497,380** attachments through order 17, of
which **486,374** are at orders 14--17. All four new inventory counts
match.

The stdlib-only Python checker interprets the paper's numerical formulas
without importing historical filters. It reconstructs the tree data,
uses the closed-form one-leaf and exceptional-parent bounds, and
enumerates all residual densities and feasible good-vertex counts.
It compares exact pairs, not aggregate counts. Its separate budget DP
permits unused block excess (isolates), and checks all elementary
exclusions against that independently computed cap or the actual core
path condition, while checking the complete circumference identity set.

| k | Trees | Exact residual pairs |
|---:|---:|---:|
| 14 | 3159 | 1016 |
| 15 | 7741 | 3965 |
| 16 | 19320 | 16124 |
| 17 | 48629 | 61467 |
| Total | 78849 | 82572 |

The branch audit passed all 1,211,478 identities:
610,798 block bounds, 63,750 path-in-cycle bounds, and 536,930
non-elementary identities (not decided by this new arithmetic checker).
The latter are covered by the original full run and the independent
supplement's profile/partition/refutation audits as applicable.

Both local executions exited 0. See
[inventory.log](inventory.log), [inventory.exit](inventory.exit),
[reductions.log](reductions.log), [reductions.exit](reductions.exit).
Run after extracting the frozen inputs:

```bash
B="$full_dir/work/receipts/final_clean_16Dec/base"
R=review35/math22
g++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined \
  "$R/tree_inventory.cpp" -o /tmp/t35-inventory
/tmp/t35-inventory "$B/phase1/audit/all_tree_layouts.txt"
python3 "$R/check_reductions.py" "$B"
```

## IV. Code review boundaries and conclusion

The reviewed general-template engines construct all integer block excess
partitions and all unused-order attachments, discard only templates
below the necessary density, and check actual graph isomorphisms before
merging partial constructions. Their same-order closure generator
branches over all allowed neighbor combinations in each degree sequence,
not one greedy realization. Their exact deletion engines enumerate every
allocation of the deficit, use only transpositions preserving the
template and prior deletion graph, and validate the actual
color-preserving permutation. Fixed roots are singleton colors.
Their witness validators recheck injectivity, actual required edges,
unmarked independent omissions, and sorted common-neighbor bounds; a
positive cycle is rechecked as a simple cycle of length >c. Prior
positive witnesses from a cache are checked on the current host. The
nonexact recursive engines branch on every edge of the witness before
memoizing success. These source-level invariants are distinct from
rerunning historical outputs.

No new mathematical contradiction or counterexample was found in these
reductions. The one specific fragile hypothesis in frozen prose (G3
independence) has an explicit replacement proof; the manuscript's old
statement that a full fresh execution was not documented has since
been superseded by the documented original run. The theorem and frozen
inputs have not been altered. All new numerical checks described here
were run successfully from the extracted inputs. This is a substantive
mathematical and computational audit, not formal verification of every
source line: the original witness/conditional clause sources and all
rooted/template/deletion engines remain part of the trusted, freshly
replayed computer-assisted proof; not all of those have been independently
reimplemented. No external approval is claimed, and no Lean kernel proof
for the new orders is claimed.
