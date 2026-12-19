# Kernel-only Target27 checkpoint recovery (18 December 2026)

The previous 11 December checkpoint accepted 83 of 84 certificate modules. The last case, Case_14_8, accepted 1,362 out of 2,619 independent blocks across the 307-block first stage and 1,055 additional second-stage blocks. One second-stage shard failed at Block605, where two finite-set presentations of the same elements were not definitionally equal. The actual error and accepted blocks are in Actions runs 48695808870 and 48718228749.

The new workflow uses the same original numerical and graph-witness data, 204 audited membership modules, and the exact hashes and original axiom reports of all 1,362 accepted subtrees. Only proof terms in the missing subtrees and the as-yet-unproved root are amended: the direct proof is tried first; if definitional equality fails, two explicit finite-set equalities must be proved by `decide +kernel` and the existing proof is transported by equality. No declaration or theorem statement is changed. The local preflight regenerated the 2,619 original subtrees, verified all 1,362 original block hashes, and verified identical theorem declarations when altering proof terms. Lean is not installed in that scratch environment, so the first CI job must independently compile repaired Block605 and audit it before the eight missing-block shards are released.

The final two jobs require an exact union of 2,619 accepted blocks and a strict numerical root; they also check the original graph witnesses and all eleven original reports. A green pilot alone does not establish the certificate, and a green certificate alone does not establish the global Target27 theorem. The permitted axioms are propext, Classical.choice and Quot.sound only.

The [checkpoint artifact inventory](target27_kernel_checkpoint_11Dec.json) records 37 downloaded, SHA-256-verified original ZIPs, including the expiring generated input and all current Case_14_8 shards. Their unmodified bytes have been retained by the author in three backup archives separate from Git. New workflow artifacts have 90-day retention requests, subject to repository limits. No change to the separate Target35 audit branch or main.

## Retry after the 18 December pilot

[Run 50418136253](https://github.com/bmr3/Erdos580Public/actions/runs/50418136253) restored and audited the 1,362 prior blocks. The real log reported:

```text
Proof-term congruence fallbacks: 63010
PASS PRIOR 1362/2619; unproved blocks 1257
'Case_14_8.fragment19461' depends on axioms: [propext, Classical.choice, Quot.sound]
GeneratedPartition/Block605.lean:41:6: error: this tactic is never executed
```

There were 100 unreachable-tactic diagnostics followed by the maximum-error limit, not a reported type mismatch or forbidden axiom. The repaired fragment that originally failed has the allowed axiom report, but the overall module did not compile successfully. Thus the accepted block count is still 1,362. The exact pilot diagnostics are retained in [artifact 17280372187](https://github.com/bmr3/Erdos580Public/actions/runs/50418136253/artifacts/17280372187).

The retry scopes `set_option linter.unreachableTactic false` to newly generated modules with deliberately optional fallback tactics. It preserves `warningAsError true`, every other linter, exact generated theorem and axiom-report lines, and the strict proof checks. Neither prior source hashes nor proof obligations are changed. The first job again requires Block605 to compile and pass all axiom reports before scheduling the missing-block matrix. The input artifact is now the SHA-256-verified regenerated-input copy from the first run (artifact 17280462522, expiry 19 March 2027); the inner generated.sha256 is checked before use.
