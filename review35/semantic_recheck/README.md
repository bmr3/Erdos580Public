# Additional proof-to-code recheck — 22 December 2026

This is supplementary, author-side evidence at the unchanged mathematical revision `0f1078ed21dfeedd18785dd97500c6de8c196d77`. It does not replace the full reproduction, change the selected proof, or constitute an external verdict. The [engine contracts](../ENGINE_CONTRACTS.md) remain the short primary review index.

## New computation

The final selected conditioned ledger has 44,176 job groups and 225,953 individual premises. Of these, exactly 56 groups (135 premises) require mode 2; the remaining 44,120 groups (225,818 premises) use mode 1.

A second C++ reference implementation was written for the conditioned profile interface. It reads the original tree layouts, prescribed cycle and extra-edge sets, and selected density keys. It does **not** read the archived positive-result fields or call the original engines. It shares the previously audited geometry table `audit/geom17_cpp.h`; thus this is an independent implementation of the profile computation, not a wholly independent proof of the branch reductions.

| Recheck | Actual result |
|---|---|
| All selected order-17 **conditioned mode-2** groups | 56/56 groups; 135/135 premises; exit 0 |
| Deterministic mode-1 sample (first and last group in each of 10 strata by core order and fixed-edge count) | 20/20 groups; 48/48 premises; exit 0 |
| Negative control: rerun the first four mode-2 groups using only mode 1 | All 22 individual necessary tests remain open; no false exclusion; exit 0 for the expected control outcomes |
| Exact-domain check, including both cached groups (trees 10142 and 14504, c=11, extra edge (11,12), m=63,64) | PASS |
| Existing exact branch/premise identity checker rerun on receipt domain | 1,211,478 branches; 225,953 selected premises; no missing identity |
| C++ profile geometry headers regenerated and compared | 11 headers, 110,372 integer entries |
| Stability threshold audit rerun | 1,588 branches, 53 large-block obligations; all 16 relevant even-threshold obligations strictly above G3/G4 caps |

The results are in [reference-two.jsonl](reference-two.jsonl), [reference-one.jsonl](reference-one.jsonl), [negative-control.jsonl](negative-control.jsonl), [exact-reference-domain.log](exact-reference-domain.log), [identity-recheck.log](identity-recheck.log), [geometry-headers-recheck.log](geometry-headers-recheck.log), and [stability-threshold-recheck.log](stability-threshold-recheck.log). The process logs and exit records are preserved alongside them. The identity check and threshold/header rechecks run existing checkers; their counts are not new positive regeneration.

## Why the reference implication is sound

- **Lemmas 2.1, 2.2, 5.1:** Choose one or two independent omitted core vertices. The reference recursively assigns distinct high images to the retained vertices, intersecting the candidate image set with the actual adjacency of every already assigned retained neighbor. At a complete assignment every edge of the retained forest is preserved. A required mask for an omitted vertex consists of its retained-neighbor images plus a chosen set of its marked leaves. The first and second leaf reservations are chosen from the unused high vertices and are disjoint. A pair of masks refers to two distinct low vertices; the omitted core vertices are independent. Lemma 5.1 then gives a partial embedding and Lemma 2.2 restores every remaining leaf. Hence every inserted forbidden mask/pair is sound; it is not necessary to generate every possible witness.
- **Lemma 4.1 and §5:** Supersets of a witnessed single mask are forbidden. For a distinguished low vertex with neighborhood N, a paired rule disables the second mask and all of its supersets only if the first mask is a subset of N. All remaining vertices have degree at most the distinguished maximum degree, and k times that degree must be at least the total cut size. The reference enumerates all possible distinguished masks except permutations among isolated exterior vertices of the prescribed graph; these permutations preserve every fixed edge and both coordinates of the profile.
- **Lemma 5.2 and §5 integer profile recurrence:** Enumerate necessary triples (x,y,z) with x+y+z=m, the fixed-edge lower bounds, the induced-cycle density cap, and the audited geometry upper bound. For each allowed-neighborhood family, compute the maximum exterior count for every cycle count by directly intersecting bitsets. For j remaining low vertices, the recurrence over exact first-coordinate sums initializes D(0)=0 and other sums to -1, then maximizes D(s-a)+v(a) over possibilities. Every actual tuple has its exterior-coordinate sum at most this bound. A surviving sum cannot be called an exclusion. This reference does not reuse the original convex-hull routine or the inherited upper-bound cache, and exact knapsack is also used for the two-mask step.
- **§6 and Appendix A:** Only the matching (tree index, cycle length, fixed-edge set, mode, density) premise can be discharged. The exact-domain checker establishes equality with the complete selected mode-2 domain. Nothing about this check independently establishes the separate hypergraph, template, or stability coverage rules.

## Remaining mathematical verification boundary

The normalization and screening reductions, marked extension, geometry bounds, split/refutation induction, rooted/deletion coverage and special partitions are written in §§2–7 of the manuscript. The source-by-source contracts identify which of these rules each engine needs. The case-specific G3 refinement was checked again against Case 3.1 and equation (43) of [Füredi–Kostochka–Verstraëte](https://arxiv.org/pdf/1507.05338), and the dense witness hypotheses of Theorem 2.3′ / Lemma 3.2 of [Füredi–Kostochka–Luo–Verstraëte](https://arxiv.org/pdf/1704.02866). In particular, the printed G3 definition does not itself assert independence of B; the manuscript's auxiliary Hamilton-cycle argument is needed for that source case. The finite threshold test cannot justify the source-case inference on its own. There is no claim that every one of the 225,818 single-mask premises was independently reimplemented, or that every line of the original C/C++ and Python engines is machine-verified. There is no new Lean proof.

## Reproduce the supplemental check

After a fresh extraction by the original `target35/review.sh receipts` or `full` procedure, use the actual work directory (for the wrapper in START_HERE, this is the evidence directory's `work/` subdirectory):

```bash
bash review35/semantic_recheck/reproduce.sh "$full_dir/work" "$HOME/t35-reference-$(date +%s)"
```

The command compiles the reference with UBSan and fails closed on any unresolved selected claim, unexpected negative-control result or key mismatch. The local computations used Python 3.12.16 and G++ 14.2.0. Individual test timeouts are not success. The new wrapper sequences the commands used in the recorded local checks; it is provided for convenience. Validate the committed text evidence with `(cd review35/semantic_recheck && sha256sum -c SHA256SUMS)`. No private correspondence is included.

## Superseding follow-up on 22 December

The [closure22 supplement](../closure22/README.md) independently regenerates all 44,120 mode-1 groups (225,818 premises), not just the sample above, and verifies their exact disjoint union with the 56 mode-2 groups. The same supplement proves the required G3 exclusion directly without an independence assumption on B. This file retains the original independent mode-2 evidence and controls.
