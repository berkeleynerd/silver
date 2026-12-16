# Independent implementation review of protected entries

2026-12-16 · [#419](https://github.com/berkeleynerd/silver/issues/419) · [PR #576](https://github.com/berkeleynerd/silver/pull/576) · #570–574

I reviewed [6318cbf5af2a55f43e4c69158c95f31846c9aa85](https://github.com/berkeleynerd/silver/tree/6318cbf5af2a55f43e4c69158c95f31846c9aa85)
against `9dfe91205c1a3ceb4521c5891562d009d2c5e8f4` and the Oracle.
**I found no blocking discrepancy in the implementation on the documented
domain.** This includes the integrated caller theorem. Complete Linux
validation and review of the closing evidence remain separate work.

## Original source and caller coverage

- `src/silver.adb` lines 815–861 try the finite route first.
  `src/silver_output_profile.adb` lines 10355–10590 retain both keyword
  positions while representing the entry as a parameterless procedure.
  Lines 11619–11679 exclude an entry at either position on every finite
  protected row. This covers unused operations as well as the direct and
  wrapper paths exercised in `tests/test_static_task_inventory.py`.
- Lines 11759–11882 check the task route. Both headers must select the
  same second operation. The barrier resolves against the private cells
  before action locals enter scope. `ApplicationEntryNative.lean`,
  `ApplicationEntrySourceRequirements.lean` and the admission and inspection
  source checks connect those tests to the native declarations and bodies.
  `ApplicationAdmissionModel.lean` lines 182–190 retain the finite exclusion.
  `StaticTaskPhysical.lean` lines 36–80 and 133–156 compare the packed
  inputs and complete results under the stated source-library and storage
  interpretations. The comparison covers failure as well as success.
- In `src/silver_static_tasks.adb` lines 86–160 the entire suffix and every
  target matter. A worker has one direct nullary call. Every operation
  must be targeted. Two operations and at most two workers force one per
  target in either order. `StaticTaskSourceSafety.lean` lines 480–623
  recover the cell index among **all** components, the initialized store,
  checked actions and the worker bound. `StaticTaskToolSafety.lean` lines
  248–309 include Main and routine callers in reachability. Null Main,
  no wrappers, isolated actions and the direct loops reduce every path
  to one worker edge. There is no nested blocking or cyclic acquisition.

## The integrated ALI argument

In `proof/Silver/StaticTaskProjection.lean` lines 143–203,
`ali_barrier` uses the original declaration offset. `ali_entry_caller`
takes successful `ReportsMatch`, the files opened through the same job's
lookup and lexical layouts of the two final streams. It derives both
phase equalities and both censuses via `accepted_reads` and
`readUnit_entries`. Main's entry-call set is empty. The package has a
queue row and five globals rows. The proof combines `package_records`
with `entry_source` and `path_is_direct` to show that target 2 belongs
exactly to the sole reachable worker. The conversion from a zero-based
worker to the producer ordinal is explicit. Neither a predetermined
worker order nor a supplied successful census enters this argument.

The qualification in `StaticTaskAliCensus.lean` lines 212–220 resolves
#582. The generic audit checks a supplied target list. Only admission
excludes a list with two entry callers. The producer's queue operand
zero also occurs in a failing two-caller case and conveys no storage
guarantee. The forward `report_match` proof keeps the producer layout,
distinct names and faithful observations as premises.

I compared `src/silver_static_task_evidence.adb` with the fragments in
`StaticTaskGraphSource.lean` lines 41–460 and the row, tail, byte and
combined interpretations. The ordinary graph and entry checks see the
same rows. Slot six is reused, every live tail field is refreshed, and
selected overlong fields cannot pass by prefix. The first exact
`ENTRY_CALLS` starts the count, optional object-qualified target and
complete trailer. Direct and locking edges use the type-qualified name.
The reader requires direct before lock, the exact footer, paired input
bytes and cross-unit checksum and release agreement. Unselected globals
fields remain opaque. Procedure-only jobs reject queue rows.

## Schedules, discharge and delivery

- `StaticTaskPrefix.lean`, `StaticTaskQueue.lean` and
  `StaticTaskHistory.lean` lines 14–95 cover arbitrary finite choices
  through activation, Main return, waiting, action and service. A closed
  call can queue without retaining the lock. Unique caller and phase
  ownership bound pending calls to one without a capacity guard in the
  transition. Release tests the resulting store and retains exclusion
  for required service. The visit belongs to the queued worker even if
  the signalling worker executes it. Resumption can be delayed.
  `StaticTaskQueueExamples.lean` supplies semantic witnesses for initial
  opening, persistent closure and the mailbox handoff from 42 and true
  to 41 and false. They establish reachability. The runtime observer
  establishes persistence during observation and external stop.
- `StaticTaskToolPipeline.lean` lines 74–140 and 159–261 separate
  whole-domain scalar and structural discharge from faithful generation,
  legitimate elimination, bounded solver completion and stepwise
  compilation. The worker ceiling comparison of 97 ≤ 97 is separate
  from base priority 48 and OS scheduling. `StaticTaskDelivery.lean`
  lines 23–109 binds observations to the same job, output and proof count.
  `ProtectedToolRoute.lean` lines 295–350 and `src/silver.adb` lines
  582–736 require package success and task assessment before the Main
  ceiling waiver. The driver compares original and support sources after
  proof and build. The trace reaches the publication request.
- I checked the shared report policy, worker dependencies and the Python
  comparisons in `scripts/check_evidence.py` lines 881–1140 and 1196–1450,
  including the repairs for #579–581. The scalar comparison counts distinct
  Why check identities at a common site and treats repeated occurrences of
  one identical label as one identity. The retained mailbox entry has
  one range check at line 14, column 28. The audit does not interpret
  every Why term. Authentic stable observations, faithful diagnostics,
  the runtime's service behavior and adequate resources remain the
  assumptions in `docs/trusted-boundary.md` lines 447–505.
- The bare Boolean read adds no owner, formal, arithmetic or conversion
  site to the previous two-action allowance. The capacity account retains
  86,946,959 projected bytes under 268,435,456 per report. The three name
  bounds fit the 4,112-byte word. Eight word payloads suffice for a row.
  The Linux x86-64 account separates the object bound of 2,664 bytes,
  the 16-byte table, two 3,504-byte workers and the reused caller record.
  Stacks and successful allocation remain environmental.
- The language, printed and machine-readable catalogue, mailbox manifest
  and Rosetta stage #577 agree on the bounded form. Events still needs
  a timed delay. Metered concurrency and Mutex need broader client
  behavior. No new solved task, fairness, deadline or eventual delivery
  follows from this increment.

## Review scope

The lead selected GPT-6.3 Astra at maximum effort. I could not independently
verify the effective backend, effort, token usage or cost. Static inspection
took 5 minutes 32 seconds from 04:40:24 to 04:45:56 UTC. I ran no builds,
tests or proofs. The lead reported successful focused Linux admission and
combined proof runs `20261216T042340-9e950ad584b9` and
`20261216T043630-89555076fb8c`. The closing review should verify the
complete native, Lean and regression results against the implementation
inputs, including retained evidence and rerun scope. The owner retains the
feature merge decision.
