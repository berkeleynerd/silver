# Final package and complete Lean checkpoint

The implementation snapshot is `0fc1527c41fe93d6b84b44b429abaeb9bbc71971`
in `tmp/actual-name-step-416`, on Linux x86-64. At the recovery boundary,
all 1,818 tracked `src/`, `proof/` and `scripts/` paths matched primary
`d2d79be7203b56a3f4c4a60381a25d853a15e4cc` exactly.

The independently accepted two-site package-binding grouping repair and its
successful parity, complete model equations and complete source bridge checks
are recorded in [the focused packet](../package-binding-grouping-correspondence/README.md).
Those successes are preserved. This baseline checkpoint ran without native or
proof source changes, a clean build or optional independent kernel replay.

## Interrupted package batch

Run `20261128T233215-68b7e22ab5dd` stopped after its log reported 849/867 dynamic
build steps. No proof diagnostic, genuine finished event, final axiom audit or
outer exit code was available. The source lead could no longer retrieve its
original exec session `30242`; the cause of disappearance was not established.
Managed status subsequently classified the run as interrupted, with no remaining
processes or worker reservations. It is not a successful focused check.

The [retained interruption](20261128T233215-68b7e22ab5dd/input-recheck.json)
includes the raw events, partial managed and outer logs, initial observation and
the recovery status. All **1,773 source inputs and two tool binaries** were
rehashed and unchanged before resuming. Completed objects remain available for
normal Lake dependency validation; the partial build is not an assurance claim.

Actual allocation was **three workers, three threads per process, CPUs 0–2,
16,384 MiB per process**. The [initial allocation record](initial-allocation.json)
describes the invoking mask, CPUs 0–7. ManagedRun narrowed that mask to its
three-worker grant. The original command's claim that all eight CPUs remained
available was incorrect; [the correction](effective-package-allocation.json)
records the effective settings. The productive process was not altered in place.

## Durable recovery and remaining complete check

Run `20261128T234803-805bb23cfc5a` resumes the identical six-target scope with
unchanged source and tool inputs:

- `Silver.ApplicationPackageDeclarationsSourceChecks`
- `Silver.ApplicationPackageSpellingSourceChecks`
- `Silver.ApplicationPackageSourceActual`
- `Silver.ApplicationPackageOriginalSourceAssurance`
- `Silver.PredicateCorrespondence`
- `Silver.PredicateExamples`

The existing native validation pattern is reused: a tmux session runs a small
scratch launcher, retaining an outer log and explicit outer return code.
[The launcher](20261128T234803-805bb23cfc5a/driver-launch.py) and
[launch record](20261128T234803-805bb23cfc5a/driver-launch.json) identify the
command and its preflight. Initial available memory was 62,958,700 KiB. The
managed grant is again three workers and three threads on CPUs 0–2, with
16,384 MiB per process. One separately coordinated Rosetta worker on CPU 7 was
reserved at launch; native validation remains serialized.

Recovery **passed** on the frozen implementation above at 03:36:30 UTC on
November 29, with explicit outer exit 0. The fresh audit covered all six targets,
1,466 modules and 196,124 declarations, with only `propext`, `Classical.choice`
and `Quot.sound`. All 1,773 source inputs and two tools were rehashed unchanged
before retention; processes and reservations were released. See the
[terminal review](20261128T234803-805bb23cfc5a/terminal-review.json).

Closing review subsequently identified [#430](https://github.com/berkeleynerd/silver/issues/430)
(ordered original elaboration) and
[#431](https://github.com/berkeleynerd/silver/issues/431) (stateful Main String
bounds). Their proof-only repairs were applied after this baseline result was
retained. The [repair record](../../bounded-library-packages-416-20261129/final-chain-repair/README.md)
records focused full-contract and consumer success, independent critical
acceptance of the repaired snapshot, and the subsequent complete check.

The retained result includes genuine managed completion and the explicit outer
exit record, followed by source/tool rehashing and fresh audit evidence.
After this focused package success and the independently reviewed repairs,
complete `scripts/check_lean.py --provenance` passed on
`fa36cfc2921fb96696c8e3ce7672494c03781c93`, including every project module,
source correspondence and the fresh axiom audit. The repair record retains its
exact complete evidence and resource release; the native owner then received the
authorized complete native validation handoff.

Routine observation is delegated to `monitor_final_package`, selected
**GPT-6.1 Sol / High**. Actual runtime model/effort and token/cost telemetry were
not exposed. Exact producer and managed timings belong to their run packets; no
whole-team elapsed-time or performance comparison is inferred.
