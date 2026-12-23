# Independent audit of the 19 special partitions

This is a new local computation under the same frozen manuscript and
geometry table, not the original partition engine replay. No original
positive-result record is read.

For the 12 exterior-path branches, choose a longest path of order (p)
in the exterior graph and a vertex with maximum cycle-neighborhood size
(n). Every neighbor set is independent on the cycle, so (yle qn).
The edge-path bound gives (zle q(p-1)/2); also (yge n), (zge p-1).
For fixed (p,n), the endpoint-to-endpoint order of the path is defined
up to reversal, while every exterior vertex outside the path may be
permuted with any other outside vertex. If (n=0), the choice of center
fixes no edge and can be ignored. Dihedral cycle symmetry is independent
of each exterior permutation. Thus expanding every saved representative
by these permutations must cover the full set of labelled configurations
that passes the necessary integer caps.

For the seven chord-star branches, let (x_0) be the smallest cycle-edge
count compatible with the integer caps. Some vertex has at least
(ceil{2(x_0-c)/c}) incident chords; after fixing it to zero, reflection
is the only cycle symmetry used. All labelled chord-neighbor subsets of
that size must be covered.

The independent Python checker explicitly expands the representatives
rather than recomputing a canonical minimum. It asserts equality with
the full labelled set and disjointness between representative orbits.
For every witness/prerequisite on a smaller optional-edge set, it searches
for an actual dihedral/exterior permutation that maps the set into the
fixed subgraph. Core embeddings are checked vertex by vertex on the
actual edge set. Distinct images and all required tree edges are checked.
Conditional premise keys and per-branch caps are compared with the exact
task domain. The three uses of (xle55) are precisely the stated
same-order packing lemma (tree 38002, (f=c=12), core maximum degree 4,
(m=66,67,71)); the cited Bollobas–Eldridge theorem remains a mathematical
dependency.

A capped version of the independent reference uses the same direct
injective mapping, disjoint leaf-reservation and integer-profile DP
algorithm documented in closure22, adding only the prescribed upper
bounds to its geometry-triple enumeration. It uses both modes freshly;
the output of `partition_replay.jsonl` is not used as input.

Actual result: **19 branches, 71,335 labelled configurations, 4,454 orbit
representatives (3,146 conditional occurrences, 118 capped-profile
occurrences, 1,190 explicit core witnesses), 70 distinct grouped jobs
and all 130 distinct accepted premises, exit 0.**

Reproduce after the original receipt extraction:

```bash
B="$full_dir/work/receipts/final_clean_16Dec/base"
R=review35/closure22/next/partitions
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined \
  -DORDER=17 -I "$B/phase5" "$R/reference_partition.cpp" -o /tmp/t35-partition
python3 "$R/audit_partitions.py" "$B" /tmp/t35-partition /tmp/t35-partition-result
```

The recorded `results.jsonl` contains each actual binary input, output,
exit and stderr, not a ledger of inferred positives.
