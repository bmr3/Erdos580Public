# Replacement for the specialized G3 refinement (22 December 2026)

**This removes the need for the Case 3.1 independence argument in the frozen Target35 proof.** It proves precisely the exclusion needed by the selected stability template domains, using the printed definition of G3, even when its part B has arbitrary edges. It does not change the theorem, the selected branch identities, or the frozen computational engines.

## Separator lemma

Let X be a 2-connected simple graph on b vertices with circumference at most c, and suppose X is a spanning subgraph of a template in G3 from [Füredi–Kostochka–Luo–Verstraëte, Theorem 2.3](https://arxiv.org/pdf/1704.02866). Write P = A union B, J = V(X) minus P, with p = |P| = b-j and j = |J|. The template has |A| = t = floor(c/2), at least two nontrivial star components on J, and all edges from J to P incident with a fixed two-element set {a1,a2} in A. In particular

- 4 <= j <= b-t;
- e(X[J]) <= j-2;
- there are at most 2j cross edges.

This uses no hypothesis on X[B].

Let Y = X[P] + a1a2 (add the edge only if it is absent). Each component of X[J] has neighbors at both a1 and a2: otherwise deleting its only neighbor in P disconnects X, contradicting 2-connectivity. In particular, there is an a1-to-a2 path with at least one internal vertex in J.

The graph Y is 2-connected. Indeed, for any v in P, X-v is connected; any path in X-v between vertices in P-v that leaves P must enter and exit at a1 or a2. Replace each such excursion between distinct endpoints by a1a2, or delete an excursion returning to the same endpoint. If v is one endpoint, only excursions returning to the other endpoint are possible. This gives paths in Y-v. Since p >= t >= 4 in the selected domains, Y has the order required for 2-connectivity.

Every cycle in Y is a cycle of X, unless it uses an added edge a1a2; in that case replace that edge by the path through J. The inserted internal vertices lie outside P, so the replacement is a simple cycle and is longer. Thus the circumference of Y is at most c.

Write the Kopylov bound as

    h(p,q,r) = binom(q-r,2) + r(p-q+r)
    U(p,c) = binom(p,2)                       if p <= c
             max(h(p,c+1,2),h(p,c+1,t))        if p >= c+1.

Then e(X[P]) <= e(Y) <= U(p,c), and

    e(X) <= U(b-j,c) + 3j-2.                 (1)

This is a new bound for present purposes that allows B to be arbitrary.

## Dense residual case

If p=c and X[P] has at most p-4 missing edges, it has a Hamilton path between any two prescribed distinct vertices a1,a2.

Here is a short proof. Add a new vertex z adjacent to precisely a1,a2. For any nonadjacent pair u,v in P, the sum of their missing degrees in X[P] is at most M+1 when M edges are missing (the pair uv is counted twice; each other missing edge is counted at most once). Hence their degree sum in X[P] is at least 2(p-1)-(M+1) >= p+1. This remains true in the graph with z, which has p+1 vertices.

Adding a missing edge with endpoint degree sum at least the number N of vertices preserves Hamiltonicity: if a Hamilton cycle after insertion uses that new edge, deleting it gives a spanning path x1,...,xN between its endpoints. Among the N-1 indices i, the conditions x1--x(i+1) and xi--xN have at least N total occurrences by the degree-sum hypothesis, so both hold at one index. Traversing the two portions of the path in opposite directions gives an original Hamilton cycle. The converse is immediate. Apply this step until P is a clique, leaving the edges at z fixed. The resulting graph has a Hamilton cycle using z, hence the original graph has one as well. Removing z gives the required Hamilton path in X[P].

Combine that spanning path with the a1-to-a2 path through J above. Their interiors are disjoint and the resulting simple cycle contains at least p+1=c+1 vertices, a contradiction.

If the block must have at least d edges, its P part has at least d-(3j-2) edges. Thus, whenever (1) alone does not contradict d, the alternative sufficient test is

    p=c,  0 <= binom(p,2)-d+3j-2 <= p-4.     (2)

Neither (1) nor (2) makes an independence assumption on B.

## Exact finite application

For tree order 17, every feasible block multiset has sum of block orders minus one at most 16. For target density m and circumference c, if its block cap sum U_total is at least m, then a block of order b must contribute at least d=m-U_total+U(b,c). Generate every multiset, every eligible batch and every such block requirement.

The script [check_g3_unrestricted.py](check_g3_unrestricted.py) recomputes these integers directly from the exact 1,588 stability branch identities in 30 batches. It independently obtains all 53 large-block obligations: 36 above threshold with odd c+1, one at/below threshold, and 16 above threshold with even c+1. Only the last 16 require the new argument.

For each of those 16, it tests **every** j from 4 through b-t, inclusive. There are 129 such subobligations. Inequality (1) rules out 116. Condition (2) rules out the other 13, all with p=c in {9,11}; at most six edges are missing. The exact rows, not only the totals, are in [g3-unrestricted.log](g3-unrestricted.log).

The G4 bound used in the original manuscript requires no change. Its graph has a three-vertex clique joined to a star forest with the prescribed leaf restrictions. A singleton contributes at most three edges including attachments; a two-vertex component at most seven; a larger star of order s contributes at most (s-1) internal edges, (s-1) leaf attachments and three center attachments, at most 3s. Consequently the total is at most 3+3(b-3)+floor((b-3)/2). G4 occurs only for c+1=10. The integer audit confirms that every relevant required d is strictly greater than its bound.

**Conclusion for template coverage.** The original high-density template list H(n,c+1,2), H(n,c+1,t), and G2 is sufficient for all 16 even-threshold large-block requirements, by Theorem 2.3 and the explicit exclusion above. No strengthened version of the printed G3 definition, no interpretation of the earlier paper's Case 3.1, and no independent-set assertion about B is needed. The generated template domains and exact-density deletion computations are unchanged. This supplements (and for this dependency replaces) the corresponding paragraphs of §6 in the frozen manuscript, while still using Kopylov and the published stability theorem.

## Reproduce

From the extracted original review work directory:

```bash
python3 review35/closure22/check_g3_unrestricted.py \
  "$WORK/receipts/final_clean_16Dec/base/audit/resolved_full.csv"
```

The recorded local execution exited zero. This is a new arithmetic test of the new mathematical implication, not an archived positive-profile replay.
