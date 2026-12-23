# Target35 — independent computational closure supplement, 22 December 2026

This supplement is for the **same literal statement**, n ≤ 35, the same original
mathematical package at 0f1078ed21dfeedd18785dd97500c6de8c196d77, and the same
selected branch identities. It does not replace the successful full reproduction
or announce a new Lean or external verification verdict.

## 1. New mathematical reduction

The [unrestricted-B G3 lemma](G3_UNRESTRICTED.md) replaces the earlier specialized
G3 independence inference in §6 of the manuscript. A separator completion and
a short Hamilton-connectedness proof suffice, applying the printed G3 definition
of Füredi–Kostochka–Luo–Verstraëte, Theorem 2.3, without an independent-set hypothesis
on B. The new arithmetic audit enumerates 129 subobligations (116 cap and 13
Hamilton-connectedness). It checks the same 16 high-density even-threshold
block requirements. See [source](check_g3_unrestricted.py),
[recorded output](g3-unrestricted.log), and [exit status](g3-unrestricted.exit).
The remaining stability hypotheses and original template/deletion engines are
unchanged; the proof invokes the published Kopylov and stability theorems.

## 2. All selected conditioned profile premises

The earlier independent reference recovered the complete mode-2 domain of
56 groups / 135 premises, including both formerly cached jobs. It also checked
22 changed-mode negative controls. The new [batch reference](reference_batch.cpp)
uses cached immutable geometry-profile bitsets and an independent injective
forest embedding recursion, actual disjoint leaf reservations, upward closure
and exact knapsack. It tests all 44,120 groups / 225,818 **mode-1** premises.
The optimized batch engine itself also reproduced the [22 expected open controls](batch-negative.log), with exit 0, not false positives. Its driver checks every result against the separate input sequence; no archived
positive column is used in the decision. All 177 shards ran freshly, exit 0.
See [log](mode1.log), [exit status](mode1.exit), and
[union gate](conditioned-union.log) (exit 0).

Together, both independent implementations of the selected conditioned rule
(the earlier mode-2 reference and the new mode-1 reference) account for
**44,176/44,176 groups and 225,953/225,953 individual premises**. The union gate
checks the exact disjoint key sets, input and output digests, the sequence of
each group and every regenerated positive bit. These are not simply the initial
full-run receipt counts.

The two references share the original, separately rederived and checked
geometry headers and the written mathematical reductions. For the soundness
of witnessed masks, distinct reserved leaves and the exact profile recurrence,
see [the original independent reference justification](../semantic_recheck/README.md).
For the batch optimization, `lower[j]` is exactly the bitset of neighborhoods
not containing j, so the upward-closure shift sets precisely the immediate
supersets formed by inserting j. Repeating for every vertex produces the
entire upward closure; geometry-profile class bitsets partition the mask space.
Intersecting those classes with the complement of the forbidden masks computes
the same maximum exterior coordinate as explicit enumeration. The DP requires
exact cycle-coordinate sums and an exterior-coordinate upper bound, so it is
a necessary test, not an asserted sufficient existence criterion.

## 3. Selected unconditioned profile branches

The [order-parametric reference](reference_unconditional.cpp) uses the same
witness and knapsack reasoning, but is compiled separately for k=14,15,16,17.
The [domain generator](profile_domain.py) reads only the branch keys and route
assignment from the selected ledgers. It does not use archived positive bits.
Every one of the 506,202 selected unconditioned profile identities has completed
a fresh **one-mask** test: 400,405 excluded and 105,797 open to the stronger rule.
See [execution log](unconditioned-one.log), [exit status](unconditioned-one.exit)
and [identity gate](unconditioned-union-initial.log).

The mode-2 test then receives exactly the open one-mask domain. Its pair
generation uses only two nonadjacent omitted marked-core vertices; distinct
high images and disjoint reservations prove each forbidden pair. The distinguished
low vertex must have maximum degree among the low vertices, so every other
low vertex is bounded by that degree. Pair rows are applied only for the first
required mask contained in the distinguished neighborhood. The other mask is
upward closed. In a pure-cycle host with isolated exterior vertices, a
dihedral symmetry of the cycle and an arbitrary permutation of the isolated
exterior vertices preserve its edges, all witness rules, both profile
coordinates and degrees. Keeping the lexicographically least cycle mask
and the initial segment of exterior vertices therefore covers every orbit.
No symmetry outside those groups is used.

A zero is **open**, never an accepted exclusion. The independent mode-2
computation is substantially more costly; the checkpoint reported below is
partial and is not represented as a complete verification of that domain.

### Exact checkpoint published here

| Tree order k | Selected unconditioned branches | Independent accepted union | Awaiting independent mode 2 |
|---:|---:|---:|---:|
| 14 | 4,752 | 4,752 | 0 |
| 15 | 20,582 | 20,582 | 0 |
| 16 | 93,181 | 93,181 | 0 |
| 17 | 387,687 | 310,602 | 77,085 |
| **Total** | **506,202** | **429,117** | **77,085** |

The published snapshot has 160 completed mode-2 shards containing 28,712
positive regenerated bits. No evaluated second-mode premise remained open
in this snapshot. The final 77,085 are not yet independently tested in
mode 2, not a counterexample or a reported engine failure. The original
full reproduction has already regenerated all these branch claims using the
original engines. See the exact input-reconstruction and union output
[unconditioned-union-snapshot.log](unconditioned-union-snapshot.log).
The snapshot exit 0 records successful verification of the completed shards,
not completion of all mode-2 jobs. The archived checkpoint, rather than
the potentially later live progress of a worker, defines these counts.

A separate [damaged-output control](damaged-control.log) was rejected with exit
1 when a positive bit in a saved result was changed; the original result was
restored after that test.

## 4. Reproduce and preserve the exact outputs

Use the original complete-review work directory (`$full_dir/work` in
[START_HERE](../START_HERE.md)), not the repository checkout alone.

```bash
bash review35/closure22/reproduce.sh conditioned "$full_dir/work" "$HOME/t35-conditioned-reference"
bash review35/closure22/reproduce.sh unconditioned "$full_dir/work" "$HOME/t35-unconditioned-reference"
```

The first command runs both conditioned references, the negative controls,
independent union gate and G3 check. The second evaluates the entire selected
unconditioned domain and **requires full acceptance** in its terminal union
gate. Running the second can be much slower than the first. The wrapper
sequences tested components; the full second-mode invocation has not yet
finished in the recorded local run. Adjust WORKERS for the machine's memory
and core count.

The actual raw outputs and completed-shard receipts are retained as compact
gzip/base64 text pieces in [evidence](evidence/). The package stores the exact
input hashes instead of duplicating the reconstructed input data. Unpack and
check them using the scripts (unpacking alone is not regeneration):

```bash
R=review35/closure22
F="$full_dir/work/receipts/final_clean_16Dec"
mkdir -p "$HOME/t35-saved-reference"
S="$HOME/t35-saved-reference"
python3 "$R/pack_reference.py" unpack "$R/evidence/conditioned-one" "$S/conditioned-one"
python3 "$R/pack_reference.py" unpack "$R/evidence/unconditioned-one" "$S/unconditioned-one"
python3 "$R/pack_reference.py" unpack "$R/evidence/unconditioned-two-partial" "$S/unconditioned-two"
python3 "$R/verify_full_conditioned.py" "$F/fresh_selected.jsonl" "$S/conditioned-one" \
  review35/semantic_recheck/reference-two.jsonl --base "$F/base"
python3 "$R/verify_unconditioned.py" "$F" "$S/unconditioned-one" "$S/unconditioned-two"
```

A fresh invocation on the same local binary builds may reuse completed mode-2
shards in a new output directory, as long as `BIN` contains the exact four
original compiled binaries:

```bash
python3 "$R/recheck_unconditioned.py" "$F" "$BIN" "$S/unconditioned-two-continued" \
  --workers 6 --chunk 32 --from-open "$S/unconditioned-one/open.jsonl" \
  --reuse-completed "$S/unconditioned-two"
python3 "$R/verify_unconditioned.py" "$F" "$S/unconditioned-one" \
  "$S/unconditioned-two-continued" --require-complete
```
The driver verifies the identical domain and binary hashes, reconstructed
input, raw output and process exit for each reused shard, and computes all
other shards freshly. On a different binary build it deliberately rejects
reuse; regenerate there. Successful prior results are not a reason to skip
the independent check on a different machine. The process exit of the
unconditioned evaluator indicates completion of evaluation only: use the exact
union checker with `--require-complete` for the whole domain.

## 5. Scope of mathematical closure

The full original computational replay already passed the complete 1,211,478
branch identity join. This new supplement removes the specialized G3
source-case dependency, and adds an independent check of **every** selected
conditioned positive. It does not claim that the independent unconditioned
reference has recovered all original positive branches, or independently
reimplement the later hypergraph, explicit refutation, host-template,
deletion and partition engines. Those retain their actual original fresh
replay and [documented engine-to-lemma obligations](../ENGINE_CONTRACTS.md).

The proof is computational and relies on the soundness of the written lemmas,
the cited mathematical results, the checked enumeration and executable
checkers; no additional conjecture or unverified positive archive is introduced
by this supplement. The earlier Target27 result remains its own dependency.
This is author-side evidence for further review, not a new verdict from a referee.


## Completed independent follow-up (22 December 2026)

The [final independent audit](next/FINAL_INDEPENDENT_AUDIT.md) supersedes earlier partial-checkpoint descriptions. All 506,202 selected unconditioned profile identities are now independently accepted, in addition to every one of the 225,953 conditioned premises. A fresh independent audit also expanded all 19 special-partition domains and regenerated their 130 premises, and independently checked every inference in the 153 selected refutation proof trees, given their separately checked forbidden clauses. Original template/deletion and clause-source obligations remain part of the successful full replay. The downloaded Actions artifact and actual local output are preserved; no external judgement is implied.
