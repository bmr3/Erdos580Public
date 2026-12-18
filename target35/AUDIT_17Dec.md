# Target35 review audit — 17 December 2026

## Scope and verdict

A genuine computer-assisted finite extension is under review, not an
all-orders solution or a new Lean proof. I did not identify a contradiction
in the mathematical reductions inspected, but this is an AI-assisted internal
audit, not an independent human referee verdict. The previous exact-identity
join succeeded; complete independent regeneration from empty output ledgers is
still an outstanding end-to-end test.

## Checks actually performed against the repository

Pinned input: `bmr3/erdos580`, commit
`7a2fc7ef055947992047c453261f0b363c7e2d8f`, directory `target35`.
The 36 numbered frozen archive parts and separate evidence tarball were
queried individually through GitHub and matched to the reconstructed local
Git blob SHA-1 and byte lengths (37/37). The archived ZIP and evidence
tarball SHA-256 and all nested manifests were verified. The local
reconstruction from these verified bytes and the Git scripts (not a new
authenticated git clone) ran the published `prepare_archives.sh` and
`replay_integral_receipts.sh` in a new work directory. Exit 0.

| Check | Actual result |
|---|---|
| Frozen parts and evidence | 37/37 Git object identities matched |
| Global branch join | 1,211,478 / 1,211,478 |
| Residual pairs | 82,572 |
| Profile branches | 506,202 |
| Selected conditioned premises | 225,953 / 225,953 in 44,176 grouped jobs |
| Fresh hypergraph replay from no output ledger | 153 / 153 trees, 1,113,661 nodes |
| Fresh new clause witness check | 53 families, 42,587 representatives, 1,600,086 expanded clauses |
| Fresh inherited hypergraph dependency identities | 10,049 / 10,049, exact match to accepted domain |
| Fresh single-edge selection | 3,538 / 3,538 exact records |
| Fresh color witness/dependency selection | 5,893 / 5,893 exact records |
| Fresh original-profile family `two_independent_profile_two_independent` | 69 jobs, 1,715 positive identities, exact records |
| Fresh general-template selected order 16 | 25/25, no redundant legacy searches |
| Fresh short/chord14 and auxiliary15 | 28 short + 3 chord branches, 89 aux branches, 179 jobs, 870 premises; minimum slack 1 |
| Stability threshold arithmetic | 1,588 identities in 30 batches, 53 block obligations; all 16 high-density even-threshold requirements strict |
| Fresh lower-density check | all nonpath targets with core order >=4 excluded at m=2k via peeling |
| Fresh G3 bridge arithmetic/witness audit | passed for t=4,5,6,7 |
| Negative controls | missing (exit 2), duplicate (1), missing positives (1), wrong density (1); all rejected |
| New assembly with incomplete inputs | rejected; no false success |

Outputs for the new replays were separate from accepted checkpoint ledgers.
The full fresh conditioned domain and all other selected computations have
not been repeated again in this review; the existing accepted checkpoint and
previous staged run remain evidence. The new orchestration separates three
levels: receipt check, individual regeneration, and final new-output
assembly. Its final all-regenerated invocation remains untested end to end.

## Mathematical review

* Minimum-edge normalization, reduction of odd orders, leaf extension,
  density and the equality-case relocation, bipartite peeling and exceptional
  parent arguments were examined in the manuscript. The divisibility
  inequality in the density equality case is restricted to that case.
* Marked extensions require a single common omission set, injective maps,
  separate reserved leaf images, and distinct vertices in the low-degree
  part. The manuscript now states that a forbidden mask corresponds to a
  singleton **omitted set**, not necessarily a one-element mask.
* The convex profile upper envelope and integer dynamic programming
  recurrence are necessary relaxations; a failed test proves exclusion, a
  successful necessary test does not prove existence.
* The longest-cycle geometry is now an explicit lemma and proof, including
  the pairwise compatibility cap, chord prohibition via spanning paths and
  finite maximization over exterior degree multisets.
* The G3 family in the printed stability classification is not assumed to
  be independent in its B part without justification. The specific Case
  3.1 construction and Corollary 2.10 of Furedi–Kostochka–Verstraete I,
  combined with the dense-witness argument in II, support the specialized
  bridge; the corollary's four-edge/two-component condition and density
  threshold were checked against the published text. The arithmetic alone
  would not justify this application.
* The extremal equality version of Erdos–Sos, the stability cover, packing
  theorem, and cited known tree classes are genuine mathematical
  dependencies. This review did not independently reprove their general
  theorems. The full primary PDF of the cited Riordan–Scott v3 was not
  retrievable during this review; available bibliographic statements support
  the equality characterization, not a line-by-line new proof of it.
* The exact join does not establish that every positive produced by a
  C/C++ engine is mathematically sound. The remaining proof-to-code
  obligations and trust assumptions are detailed in the earlier closure
  audit. An external specialist should particularly inspect the common
  masks, symmetry/deletion closure and refined stability cover.

The main manuscript now credits Zeraoulia through 19, Marshall through 21,
Jain through 25, and the separate Target27 reconstruction reported by
Erdos Problem a Day. The previous Lean trust assumptions (including native
computation) are explicit. Computational provenance is in an appendix;
the proof remains in the body. The original 16 December manuscript and
archives are unchanged. The new 15-page PDF was compiled from its LaTeX
source with final references resolved.

## Reproduction changes

See REPRODUCE_FRESH.md. Added orchestration and negative-control scripts only,
not new combinatorial engines or optimizations. The original archive scripts
remain the sources of the actual exclusion logic. The directory link
restoration and exact 17 split reproduce the input domain; the helper for 25
general-template branches avoids the original unneeded follow-on search.
The older selected audit has not been renamed a complete fresh theorem gate.

The public copy includes the two frozen archives and the selected search sources. The original private commit identifies the audit inputs. Reviewers can use the public commit and the two SHA-256 digests in archives.sha256. The public edition adds an explicit path-core argument and explains the minimum-density recursion. The additional fresh order-16 auxiliary run completed with 1,675 jobs and 8,496 claims, matching the accepted records by key. The all-family regeneration remains untested end to end.
