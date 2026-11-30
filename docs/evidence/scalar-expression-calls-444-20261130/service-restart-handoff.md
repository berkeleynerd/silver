# Service restart checkpoint — 2026-11-30

The owner requested a safe pause and chose to let the running native proof finish. All implementation and validation launches stopped at that boundary. Native source repair `ded2917441127e6fd8d5a511ec041f43b4517cba` is committed; its source SHA-256 is `a7f87d12a52e39916ed313b225fc52cd77cbb1c2daa6ae9e15a889f4fbefb6e5`.

## Final native result

Managed run `20261130T173909-fceac5e5128f` completed successfully at 17:58:25 UTC in 1,152.854 seconds. It checked the complete `Read_Relation_Into` helper with the final audit policy: 2 flow and 157 proof records, all discharged, with no skips or assumptions. The new `Refine_Slot_Into` helper previously passed `20261130T173706-5abc8a23593c` (1 flow and 7 proof records). The exact caller probe `20261130T173759-1d90b675f994` passed three selected records before the complete caller run. Earlier failed attempts retain their failed status.

The run used five managed workers on guest CPUs 0–4, within the host's shared eight-CPU allocation. This is focused helper assurance, not the feature-wide native checkpoint. The subsequent build, regressions and complete native/Lean assurance remain pending.

## Saved proof and remaining work

Verified proof tip `f507e9ac87` passed `20261130T173752-79abd7206521`, auditing 25,382 declarations for `Silver.ScalarCallExpressionActuals`. That commit is not yet integrated into the delivery branch. Local branch `checkpoint/444-lean-restart-20261130`, commit `3709ee06f3`, separately preserves the uncompiled `ScalarCallSourceFormals` draft and detailed proof handoff. Do not claim the draft as verified. The evidence checkpoint `920dbaf473` also awaits integration/reconciliation.

A second Claude Fable 5.2 Max call-effects design review completed before the pause. Its report and execution/input packet are saved in the local restart packet. Assess and disposition it after resumption; the missing Boolean-read join and explicit writable-identity distinctness check must be addressed before enabling calls. The earlier design review already has its recorded response.

Original-source table construction and source correspondence, remaining typed call consumers, initializer semantics, expression-function bodies, integrated assurance, Rosetta updates and delivery review remain open under #444 and its child issues. No capability completion or merge is claimed.

## Restart location

The repository-root `.silver/restart-checkpoints/20261130-444/README.md` is the local resume entry point. It is outside repository `tmp/`, on the persistent host mount, and contains verified Git-bundle metadata, source patches/snapshots, scratch archives, native and Lean handoffs, completed Claude packets and terminal run records. Warm caches stay in their existing worktrees and the shared managed registry stays under `.git/silver-runs/`. Keep those worktrees and caches in place.

The primary worktree is `tmp/named-array-parameters-410` on `feat/scalar-expressions-444`; the proof worktree is `tmp/actual-name-step-416` on the checkpoint branch. Root `main` is intentionally behind and contains unrelated local changes; do not reset it. After owner resumption, recheck worktree status, paths, managed reservations and eight-CPU detection before following the recorded next focused checks. Worca remains stopped.
