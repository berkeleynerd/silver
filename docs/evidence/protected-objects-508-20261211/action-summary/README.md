# Protected procedure runtime-summary repair — 2026-12-11

This bounded #417/#510 repair follows the independently confirmed diagnostic in
`26d59615b9392015a619aace7ea1caa2c8fff66e`. The source/model/contract contradiction
was checked against operations commit `e6467d3dfb`; the repair starts from its
later `6b88eb82ba` and preserves the newer #509 native proof annotations.
This record is focused evidence, not complete protected-feature assurance.

## Exact implementation

Prerequisite commit `243bf46a95` imports the exact output body,
`ReviewedOutputShape.lean` and `ScalarInitializerArrayWorkers.lean` from the
checked #509 `7c99aaedf1` input. The pre-repair output-body SHA-256 is
`884992f44a0acf99a901b629bebc27426c5b815e86fadf07a0d1d2bb28d2540d`.
Its 73 added Static ghost lines remain intact.

`Package_Completion_At` now explicitly assigns `Procedures.No_Effects` to a
protected procedure and retains `Completed_Effects (Result.Scan)` for an
ordinary procedure. The repaired output-body SHA-256 is
`72927fee283d829a7305e075618e139ac45e6e39848954aaed70a8aa375f2969`.
Only that assignment changes relative to the #509 output body. The Current
completion model updates only `ArmResult.runtimeEffects` inside its existing
`Option.map`; masks, assignment, direct callees, acquisition and rejection
guards remain the same. Its source renderer, both candidate token lists and
reviewed complete-source token snapshot change together.

The explicit reset also handles arbitrary incoming metadata; merely skipping
the old assignment would preserve an arbitrary prior summary. No global path
completion rule, caller-world domain, contract, obligation or proof limit is
weakened.

## Focused results

- Model run `20261211T190814-89a9aa4c4414` passed
  `Silver.ProtectedCompletionEffects`: 74,862 declarations / 763 modules,
  standard foundations only. Build 5.967 s, fresh audit 6.848 s, managed elapsed
  43.992 s. All 2,836 captured source inputs match the repair. The theorems cover
  action and ordinary procedure summaries, functions, rejected endings, exact
  payload preservation, installed metadata, and empty-event semantics for both
  incoming validity flags. See `model.log`, `model-evidence.json`,
  `model-events.jsonl` and `model-input-comparison.json`.
- Native compiler build `20261211T190759-1e4ea8f22f2f` passed on the repaired
  source. See `build.log` and `build-events.jsonl`.
- Actual-executable regression `20261211T190935-351d530c14ee` passed in 1.366 s
  test time: nine argument/caller cases plus a static control. A direct quiet
  protected call and an ordinary wrapper no longer establish invalid-input
  rejection; explicit or guarded rejection remains accepted. Ordinary quiet,
  rejecting and output procedures retain their distinct behavior. See
  `regression.log` and `regression-events.jsonl`. These examples supplement the
  full-domain theorems; they do not establish universal assurance.

The first model attempt failed only the unused-simp-argument linter; its log is
retained. The first build preflight rejected an Alire executable symlink outside
the selected installation; it ran no compiler. Setup now uses isolated native
tool/cache directories and regenerated installation paths. A consumer-check
launch was rejected before validation because the regression held the artifact
workspace lock; it was restarted after the test finished. These attempts are
retained as setup/coordination diagnostics, not proof failures or successes.

## Pending at this checkpoint

The direct Lean consumers and source candidate check are running on CPU 2.
The complete native `Package_Completion_At` contract is running on CPU 3, using
a copied matching-policy cache from the quiescent Boolean-array repair workspace
(`native-cache-reuse.json`); new source and complete-helper coverage must still
pass. The direct native callers and the regenerated complete-source
`ProtectedCompletionActual` check follow these focused successes. Final joined
native/Lean assurance and independent integration review remain with the lead.

Native Linux x86-64; Lean 4.34.1; each concurrent repair job has one worker and
one allowed CPU, with Lean using one process thread and 16,384 MiB. CPUs 4 and 6
remain with their owners. The explicit resource reason records the host's
eight-CPU allocation and the concurrent repair lanes. Native model/effort and
token/cost telemetry are unavailable; no live setting change is claimed.
The harness goal is null. CLI memory was not updated. No publication or feature
merge was performed.
