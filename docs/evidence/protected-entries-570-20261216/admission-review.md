# Independent review of #419 admission and queue safety

2026-12-16 · Draft PR #576 · #570–572

Reviewed `16370a91bfc7e87abb8eefae55e36282de3ef325` against
`9dfe91205c1a3ceb4521c5891562d009d2c5e8f4`, including the queue examples
from `24f72ec5b6`. **No blocking finding in the reviewed scope.** I found
no admitted extra caller, wrong barrier binding, early release, or path
that relies on the barrier to establish scalar safety.

## Coverage finding

At the target, `tests/test_static_task_inventory.py:209–247` exercises
mismatched entry headers through task inspection. The finite route runs
first and merits its own no-task control. I reported this as nonblocking.
I subsequently inspected the added test in `11fcc5ffed`. It covers an
accepted procedure control, matching entry headers and each mismatch,
both directly from Main and through a wrapper. This addresses the test
design gap. I did not run it.

## Source and admission

- I compared the pinned Ada body to the generated certificate and
  reviewed shape in memory. All 11,884 line leaves and 11,883 joins
  reconstruct the file including its trailing newline. The 126,520
  tokens agree across the line certificates and 13 shape sections.
  The SHA-256 of `src/silver_output_profile.adb` is
  `504fd3239cb877896f90f96dbffe20a2d253f84228edc396233e032bf9151006`.
  I traced the original `include_str` through `OutputBodyCertificate`,
  `ReviewedOutputShape` and `actual_complete_shape` in `OutputSourceBridge.lean`.
  The typed bodies and checks in `proof/Silver/ApplicationEntryNative.lean:111–200`,
  `ApplicationEntrySourceRequirements.lean:35–74` and
  `ApplicationEntrySourceChecks.lean:13–37` connect the new helpers to the
  source argument.
- `src/silver.adb:828–849` gives finite acceptance precedence.
  `src/silver_output_profile.adb:11619–11679` checks both source headers
  on every finite row. The shared reader keeps the raw name and keyword
  positions and requires a bare name between `when` and `is` for the
  entry completion (10355–10397, 10419–10464, 10557–10590).
  See `ApplicationAdmissionModel.lean:79–112,182–190`,
  `ProtectedSignatureReaders.lean:27–57` and
  `ApplicationTaskEntries.lean:13–94`.
- The task route requires a null Main, matching entry headers only on
  the second of two protected rows in the entry case, and a Boolean
  from the original private declarations (11759–11882). The later
  lookup uses the packed text at the original body name end. Successful
  completion already consumed the nullary entry header through `is`
  within the body unit, so appending Main cannot change that guard
  token. This reasoning uses full successful traversal. `EntryBinding`
  alone does not establish parsing or independently equate the scans.
- `src/silver_static_tasks.adb:86–160` and
  `StaticTaskInventory.lean:112–166,188–251` account for the worker
  suffixes and direct nullary targets. Together, coverage of both rows,
  at most two workers and one target per worker give one entry caller
  in either worker order. `StaticTaskToolSafety.lean:248–309` covers
  potential transitive calls including Main and excludes routine edges.
  `StaticTaskSourceSafety.lean:246–350,389–443,480–623` connects the
  initializer fold, absolute declaration index, incoming store, checked
  rows and dispatch. The guard read is separate from body effects.
  Scalar checking ranges over the full declared domains.

## Scheduling and limits

- In `StaticTaskPrefix.lean:33–56,81–159,172–217,346–425` and
  `StaticTaskQueue.lean:18–91,117–197`, a closed submission queues,
  relinquishes the lock and leaves the store unchanged. Caller uniqueness
  and one outstanding call per worker imply the queue bound. Release
  requires no eligible call on the updated store. If the producer opens
  the barrier, it retains ownership across intervening selections until
  the queued body runs on that store. A ready worker still needs a new
  submission. Procedure-only programs exclude the new phases and still
  allow shared targets. `StaticTaskHistory.lean:25–93` tracks prefixes
  including pauses during activation and service.
- `StaticTaskQueueSchedules.lean:55–156` and
  `StaticTaskQueueExamples.lean:93–143,151–194,198–318` cover initially
  open, permanently closed, delayed producer and mixed Integer/Boolean
  stores. Service takes the internal (42, true) state to (41, false)
  before release. These are constructed semantic examples.
  `Prefix.closed_wait` assumes all action transfers on closed states
  preserve closure, including the entry transfer. General prefix safety
  does not depend on this sufficient condition or on eventual opening.
- The physical argument remains conditional on the worker reading,
  execution contracts and storage. Physical generation, solver completion
  and compilation correspondence have external premises. See
  `StaticTaskPhysical.lean:36–80,133–156`,
  `StaticTaskToolPipeline.lean:159–225,247–299`,
  `docs/assurance.md:292–306` and `docs/trusted-boundary.md:447–479`.
  The closed worker witness and trace uniqueness remain under #542.

I performed static review only. I ran no build, test, native proof or
Lean replay. This review excludes #573, integrated validation and the
overall merge decision.

## Review record

The lead selected GPT-6.3 Astra at maximum effort for this independent
Codex review. The reporting interval was about six minutes on December 16,
from 02:26 to 02:33 UTC. Live settings, token counts and billing were
unavailable for independent verification. No native execution time is
attributed to the reviewer.

The lead recorded the coverage finding as
[#578](https://github.com/berkeleynerd/silver/issues/578). The test
in `11fcc5ffed` passed on Linux in `20261216T023224-6012049dd245`
at `9fbbaa34d8`. No admission or proof change was needed for the finding.
