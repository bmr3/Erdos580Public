# Independent profile continuation — 22 December 2026

The original full Target35 replay already passed. This supplement is a
separate independent implementation audit; it does not run the original
full workflow again and does not change the frozen mathematical package.

The recovered local checkpoint has 248 fully completed mode-2 shards, 52,419
accepted identities and no open result in those shards. The original
mode-1 run independently accepted 400,405 of 506,202 branches, so the
verified union is 452,824. Only the remaining 53,378 identities are
assigned to new workers. The [actual union log](union-before-ci.log) and
[packed results](checkpoint/) preserve the raw local output and exact
receipts. The local compute process was interrupted intentionally after
the checkpoint; incomplete shards are excluded.

The [distributed driver](distributed.py) reconstructs each shard from the
frozen input domain. Its plan is deterministic and disjoint, and it runs
the original independent reference C++ implementation, not the archived
positive route engine. A worker must produce its actual output and exit 0;
zero bits are open tests, not accepted exclusions. A separate union job
checks every original identity, output digest, exit, source and partition
provenance, and requires every branch to be positively excluded. A green
worker or a green receipt check is not sufficient.

The workflow is `target35-independent-profile-continuation.yml`. At the
time this package was prepared the distributed run had not yet completed.
There is no changed external review verdict here.

## Completed follow-up

The [final independent audit](FINAL_INDEPENDENT_AUDIT.md) supersedes the
previous running status. Actions run 51209842866 completed successfully:
all 53,378 missing independent mode-2 identities were positively
regenerated, and the final exact union was 506,202/506,202. The actual
artifact was downloaded and its raw results independently rechecked.
See the final audit for the new partition and refutation-tree checks.
