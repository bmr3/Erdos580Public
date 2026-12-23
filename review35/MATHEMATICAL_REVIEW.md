# Reduction and source review — 18 December 2026

Scope: a targeted internal mathematical review of the manuscript at the frozen
revision, with executable evidence where available. It does not certify every
line of every positive-producing engine or constitute an external peer review.

## Common reductions

* Minimum-edge normalization: if there are k+1 high vertices in a minimal
  counterexample, every edge must have two degree-k high endpoints, forcing a
  clique of order k+1. Once exactly k high vertices remain, deletion implies
  the low part is independent and all high degrees are k. Restriction of an
  embedding and odd-order vertex deletion give the advertised range.
* Leaf restoration: fewer than k used images and an already embedded
  degree-k high parent guarantee a free neighbor. Omitted low parents
  must have their reserved leaves supplied before the high-parent extensions.
* Density and degree caps: the strict lower bound, core upper bound and
  one-external-vertex degree cap use the equality case of Erdős–Sós.
  The primary source at https://arxiv.org/pdf/2609.15893v3, Theorem 2, has
  been checked: a tree-free equality graph is regular of degree k-2 and,
  for a nonstar tree, a union of cliques of order k-1. Thus the stated
  equality invocations are within its hypotheses.
* The exclusions of diameter at most five and paths with a star attached
  at one vertex are supported respectively by https://arxiv.org/abs/0712.3382
  and Corollary 9 of https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf .
  The original statements use edges, while a target of k vertices has
  k-1 edges; the host's k high degree threshold is sufficient. A path
  with an attached star can be enlarged within that class if needed.
* The rectangular peeling argument counts deleted edges once. The
  one-leaf improvement allows a survivor of restricted original degree,
  and its piecewise affine cap is maximized at the break point.
  The exceptional-parent and multiple-parent reductions first reserve
  enough low-parent leaf images, then restore high-parent leaves.
  The separate order-28 numerical classifier reproduces exactly all 1016
  residual pairs. This is evidence that the arithmetic implementation
  matches the reviewed inequalities, not a formal proof of the reductions.

## Finite branch checks

* Longest-cycle restrictions: an exterior neighbor of adjacent cycle
  vertices makes a longer cycle. Two adjacent exterior vertices with
  distinct neighbors at distance one or two make a longer cycle via a
  three-edge replacement. A forbidden chord creating a spanning path
  between two neighbors of one exterior vertex also extends the cycle.
  Maximizing over independently compatible degree multisets relaxes the
  possible hosts, so upper caps remain valid. The fresh historical audit
  passed independent geometry and all 11 header checks (110372 entries).
* Marked extension uses disjoint reserved leaf images on high vertices;
  an omitted set must be independent and use distinct low images.
  The degree cap, upward mask closure and convex or integer profile
  constraints are necessary conditions. The order-28 historical audit
  engines recompute both one- and two-omitted-vertex claims from fresh
  outputs. UBSan checking is additional testing, not a correctness proof.
* Refutation trees split optional edges into included and excluded
  branches; a conflict must be implied by selected edges. A clique cover
  of remaining conflicts bounds selected cardinality by the number of
  groups. The supplementary checker revalidates 519281 graph clauses
  and 11699 proof nodes for order 28, with different C++ search code and
  a nonrecursive Python proof interpreter.
* Short templates: the per-block minimum density obtained by subtracting
  the other block caps is checked against Theorem 2.2 of
  https://arxiv.org/pdf/1704.02866 . At circumference 9 there are no
  feasible large blocks in the selected order-28 template jobs. At
  circumferences 8 and 10 all feasible large blocks meet the odd-threshold
  hypotheses and exceed the edge count of the H(n,k,2) alternative.
  Thus the H(n,k,t) templates used by the replay are sufficient.
  The fresh embedding/deletion checker rechecks requested maps, disjointness,
  degree lower bounds, and actual isomorphisms used in pruning.

## What remains for an external verdict

The complete selected regeneration through host order 35 has since passed
with exit 0 and terminal assembly (see [FULL_REPLAY_RESULT.md](FULL_REPLAY_RESULT.md)).
The [engine-to-lemma contracts](ENGINE_CONTRACTS.md) summarize the exact decisions
and manuscript references for that replay. The reviewer should assess the
soundness of all later conditional profile, hypergraph, stability, template
and partition engines, especially the specialized G3 independence argument and
its precise case hypotheses. These obligations are documented in the original
manuscript and closure audit. A full rerun, even on independent hardware,
cannot by itself certify that an implemented mathematical rule is sound.
The focused replay is useful evidence for order 28, but it is not a Lean
formalization and reuses the package's independent profile and other witness engines.

### Additional check of the specialized G3 dependency

The earlier stability paper https://arxiv.org/pdf/1507.05338 defines the
F1 witness as K(t,t+2) with at most t-4 cross edges missing. In Section 4.5,
Case 3.1 produces two components admitting length-three attachment paths
with endpoints in A. Equation (43) confines the other attachments to A.
The later stability paper https://arxiv.org/pdf/1704.02866, Theorem 2.3'
and Lemma 3.2, explicitly uses this classification on the original graph
containing the dense witness. These are the source hypotheses needed by
the manuscript's narrower G3 independence argument. Inserting the two
universal auxiliary vertices, choosing any two specified B endpoints,
and substituting the internal edge and external path as in the manuscript
produces a cycle of length 2t+2, contradicting the circumference bound.
The source's case-specific attachment restrictions are essential; the
printed abstract definition of G3 alone would not justify independence.

The clean historical audit additionally passed `g3_bridge_check.py`
on all 1, 25, 630 and 18424 maximum deletion sets at t=4,5,6,7 respectively,
with explicit Hamilton cycles containing the prescribed auxiliary edges.
The regenerated threshold gate found exactly 53 large-block requirements:
36 odd-threshold, 16 even-threshold (each strictly above both G3 and G4
caps), and one clique/closure requirement. This supports the narrower
case-specific cover. A complete audit of every later embedding/partition
implementation remains outside this targeted source check.

### Packing dependency and focused geometry check

The 12-vertex application of Bollobas--Eldridge is within the usual
packing theorem's degree and edge-sum hypotheses. The restatement in
Theorem 4 of https://kostochk.web.illinois.edu/docs/2016/dm16-gmy.pdf
lists all seven exceptional pairs, each of order at most 9. A nonstar
12-vertex tree has maximum degree at most 10, and a complement with at
most ten edges has maximum degree at most ten. The total is at most
21 edges, so the packing theorem applies. The separate finite packing
replay was also accepted in the clean historical audit.

The focused order-28 script now reruns geometry and the actual profile-header
comparison before invoking positive-producing engines. The additional fresh
geometry and density checks on the local order-28 extraction are recorded
in geometry-fresh.log and geometry-fresh.exit.

### Superseding mathematical supplement (22 December)

The original full run has since completed successfully. The earlier specialized G3 inference is no longer needed: [G3 without an independence assumption on B](closure22/G3_UNRESTRICTED.md) gives a direct separator and Hamilton-connectedness proof, with an exhaustive independent audit of all 129 relevant subobligations (116 edge caps and 13 Hamilton-connectedness cases). The [closure supplement](closure22/README.md) also records fresh independent regeneration of all 225,953 selected conditioned premises, and a partial second-implementation audit of the unconditioned profile domain. These updates supersede the historical status statements above, not the frozen manuscript or original receipt evidence.


## Completed independent follow-up (22 December 2026)

The [final independent audit](closure22/next/FINAL_INDEPENDENT_AUDIT.md) supersedes earlier partial-checkpoint descriptions. All 506,202 selected unconditioned profile identities are now independently accepted, in addition to every one of the 225,953 conditioned premises. A fresh independent audit also expanded all 19 special-partition domains and regenerated their 130 premises, and independently checked every inference in the 153 selected refutation proof trees, given their separately checked forbidden clauses. Original template/deletion and clause-source obligations remain part of the successful full replay. The downloaded Actions artifact and actual local output are preserved; no external judgement is implied.
