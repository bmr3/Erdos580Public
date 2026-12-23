# Target35: completed independent profile-domain audit and supplementary proofs

**Same theorem:** the vertex formulation of Erdős Problem 580 for n ≤ 35.
The frozen `target35/` mathematical package remains exactly the one at
`0f1078ed21dfeedd18785dd97500c6de8c196d77`. The original full clean execution
passed the exact union of **1,211,478 branch identities** and the gate
`NEW SELECTED REGENERATION ASSEMBLY PASSED`. This document adds independent
computational evidence and a replacement mathematical lemma. It is not
a new external referee verdict or a new Lean formalization.

## 1. Completed independent selected profile domains

| Tree order | All selected unconditioned identity keys | Independently excluded | Remaining |
|---:|---:|---:|---:|
| 14 | 4,752 | 4,752 | 0 |
| 15 | 20,582 | 20,582 | 0 |
| 16 | 93,181 | 93,181 | 0 |
| 17 | 387,687 | 387,687 | 0 |
| **Total** | **506,202** | **506,202** | **0** |

Mode 1 freshly excluded 400,405. Mode 2 freshly excluded the entire
105,797-key remainder. The last 53,378 were split into exactly 202
previously uncomputed shards and 20 disjoint workers by the [driver](distributed.py).
The prepare, 20 workers and final union jobs all completed successfully in
[Actions run 51209842866](https://github.com/bmr3/Erdos580Public/actions/runs/51209842866)
at commit `50d47dab5597cc118d77fe0b4f39b8513fa3b194`.

The original [Actions artifact](ci-final/original-actions-artifact.zip)
was downloaded, its public SHA-256 verified, and its 450 completed mode-2
shards unpacked. The downloaded exit was 0. Its raw output and per-shard
provenance were independently rechecked against the exact reconstructed input
keys, the earlier checkpoint, and the partition plan. Both the Actions union
and the local downloaded-artifact union accepted **506,202/506,202** with no
open result. See [actual Actions log](ci-final/union.log),
[exit](ci-final/exit.txt) and [local provenance and union log](ci-final/provenance-recheck.log).
There was no repetition of the already completed original full workflow.

All 225,953 selected conditioned premises (44,176 groups) also passed the
earlier [independent complete conditioned replay](../README.md), including the
22 expected open negative-control tests. Those are logically different from
the 506,202 unconditioned branch identities and should not be added to them to
invent a new count of graph cases. Both references share the separately
audited geometry tables and the stated mathematical extension/density lemmas.

## 2. Further independent checks

| Check | Completed local result |
|---|---|
| Special partitions | 19 branches, 71,335 labelled configurations expanded, exact orbit coverage; 1,190 checked explicit core witnesses; 70 groups, 130 freshly accepted distinct profile premises |
| Refutation tree semantics | 153 selected trees, 1,113,661 proof nodes, 4,355,781 forbidden-clause occurrences; all local split and terminal inferences checked independently |
| Last-small extremal fact | all 293,930 labeled 12-edge hosts on seven vertices contain B; 42 of 352,716 11-edge hosts avoid B; ex(7,B)=11 |
| Last-small rooted halves | independent marked-rooted structure test and cut arithmetic pass for both densities |
| G3 cover | [replacement separator/Hamilton-connectedness lemma](../G3_UNRESTRICTED.md), 129 relevant subobligations (116 density caps + 13 Hamilton-connectedness), no independence assumption on B |

See [partition audit](partitions/README.md) and its actual
[log](partitions/run.log), [results](partitions/results.jsonl),
[exit](partitions/run.exit). See [refutation semantics and mathematical
justifications](refutations/SEMANTICS.md),
[checker](refutations/audit_trees.py), [log](refutations/run.log),
[each proof result](refutations/results.jsonl), [exit](refutations/run.exit),
[direct half-tree test](refutations/half7.log) and
[rooted structure](refutations/lastsmall-shape.log).

The refutation audit checks all structural/counter/geometry/embedding
terminal inferences given the explicit forbidden clauses. It does not
independently rediscover or validate every one of the 4,355,781 clause
occurrences; clause soundness is supplied by the original full witness and
conditional-premise replays. A count of occurrences is not a count of
distinct clauses. The G3 replacement supersedes the narrower independence
argument in the frozen prose.

## 3. Recheck saved evidence and fresh reproduction

For the original full mathematical package, use [START_HERE](../../START_HERE.md)
and the original full command from an unused work directory. All the
legacy, screening, exact-continuation, auxiliary, hypergraph clause,
rooted/template/deletion and stability computations remain part of that
full successful replay. The reviewer must assess the written reductions
and executable proof checkers; no claim is made that every one of them
was independently reimplemented in this supplement.

For the downloaded independent profile artifact, after the original
receipt extraction or full run, let F be the extracted
`receipts/final_clean_16Dec` directory. Unpack the one-mask and prior mode-2
evidence into new folders, then verify the actual artifact:

```bash
R=review35/closure22
F="$full_dir/work/receipts/final_clean_16Dec"
python3 "$R/pack_reference.py" unpack "$R/evidence/unconditioned-one" /tmp/t35-one
python3 "$R/pack_reference.py" unpack "$R/next/checkpoint" /tmp/t35-prior
python3 "$R/next/verify_ci_final.py" "$F" /tmp/t35-one /tmp/t35-prior \
  "$R/next/ci-final/original-actions-artifact.zip" /tmp/t35-complete-evidence \
  --sha256 b8b9ec14fe7eb5ba841f4cda783f281aa60fe30aa76c4ca842a4262d6133f182
```

This rechecks saved actual outputs and provenance; it is not a new
regeneration. To regenerate the independent profile computations from
scratch instead, run the complete `closure22/reproduce.sh` as documented
in [closure22](../README.md) (the unconditioned mode is expensive). For
the fresh 19-partition audit see its README.

The refutation semantics checker can be run independently:

```bash
B="$full_dir/work/receipts/final_clean_16Dec/base"
R=review35/closure22/next/refutations
python3 "$R/audit_trees.py" "$B" /tmp/t35-refutations
python3 "$R/lastsmall_shape.py" "$B"
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined \
  "$R/half7_direct.cpp" -o /tmp/half7-direct
/tmp/half7-direct
```

## 4. Claim boundary

The independent selected unconditioned profile domain is now completely
closed. The other independent domains listed above are also complete,
and the original full computation has already succeeded. The package
gives a computational proof under the stated original mathematical
reductions, cited theorems and correctness of the proof checkers, not a
Lean kernel certification of orders 28–35. The separate Target27 result
is still its earlier dependency. The supplement introduces no new
unproved conjecture. Remaining review concerns are the ordinary
semantic soundness of all mathematical reductions and original engines
(in particular the separately freshly replayed template/deletion and
clause-source generation/checking). These are not untested profile
identities. The external verdict belongs solely to the reviewer.
