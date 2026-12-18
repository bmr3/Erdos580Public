# Reviewer-facing summary (draft; not submitted)

Target35, frozen at commit `0f1078ed21dfeedd18785dd97500c6de8c196d77`, now passes the specified clean-checkout `target35/review.sh full` procedure on GitHub Actions. The actual process exit code is 0 and the final new regeneration assembly gate passes: all 1,211,478 identities, 225,953 selected fresh premises, and zero missing premises. The fresh conditioned stage goes from 0 to 44,176 completed groups and 225,953 completed premises. All four negative controls are rejected.

Full run: https://github.com/bmr3/Erdos580Public/actions/runs/50404660300
Full artifact: https://github.com/bmr3/Erdos580Public/actions/runs/50404660300/artifacts/17276367608

A focused supplementary recheck of the first new even host order, n=28, also passes (exit 0, 12,192/12,192 branches), with independently written inventory, certificate/witness and coverage checkers and fresh runs of the package's remaining selected engines.

Focused run: https://github.com/bmr3/Erdos580Public/actions/runs/50407622575
Focused artifact: https://github.com/bmr3/Erdos580Public/actions/runs/50407622575/artifacts/17275697600

The downloaded artifacts, their original logs and exit codes, and reproduction instructions are preserved in this directory; the Actions ZIP digests and internal manifests have been checked. See [FULL_REPLAY_RESULT.md](FULL_REPLAY_RESULT.md) for the exact provenance, commands and limitations. These are staged computational reproductions, not a new Lean proof or a completely independent implementation of all the engines, and no external verification verdict is asserted. We invite review of the mathematical reductions and the regenerated computational evidence.
