# Target35 — computational audit

This directory is intended for the frozen December 15 Target35 reproduction package. The target is Erdős #580 for n ≤ 35. This is not yet an unconditional proof.

The complete package is `Target35_integrated_replay_audit_15Dec.zip`, SHA-256 `e915de54a4bca084aad20b3c37fcfd9528504d11a3a4e4584e870482f3c67038`. Extract it here, preserving the nested `inputs/` archives. From the extracted directory run `sha256sum -c SHA256SUMS` and `bash replay_integrated.sh /absolute/path/to/final-replay fresh-selected-and-hypergraphs` in Linux with Python, NetworkX 3.6.1 and GCC.

The existing replay is a selected integrated audit, not a complete proof replay. Historical generator exhaustiveness and auxiliary bound soundness remain obligations. Do not claim closure merely from successful execution.

The binary package is not included in this initial documentation commit.
