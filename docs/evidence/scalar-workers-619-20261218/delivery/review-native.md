# Independent review of scalar worker admission and evidence

I reviewed `020b54e3c16cd554b73b3703290a2193de98aced` against
`9b36cab0f353ed470243b3840a7e240880746dcd` for #615, particularly
#616, #617 and #619. **Changes requested before the integrated checkpoint.**
The findings below concern the independent report audit, its summaries and
one missing capacity argument. I found no concrete unsafe source accepted
by the changed native reader, or failure of the documented conditional
runtime transfer argument, in this inspection.

## Findings

1. **A legal worker local can fail the original Why audit.**
   `scripts/check_evidence.py` lines 1504–1513, 1532–1541 and 1658–1661
   omit the producer's additional reserved names `bool`, `int`, `real`,
   `unit`, `result` and `string`. Change the three worker occurrences of
   `Candidate` in `samples/scalar_worker/protected_example.adb` lines
   45, 49 and 50 to `Result`. This passes the name comparisons in
   `src/silver_static_tasks.adb` lines 344–349. The audit then expects
   the short name `result`. The producer escapes it to `result__` while
   the module suffix stays `__result`. The retained `unused` case's
   `protected_example__decode.gnat-json` illustrates this distinction for
   an ordinary local with that spelling. See the pinned SPARK source
   `src/why/gnat2why-util.adb` lines 466–475, 1594–1595 and 1993–2000,
   and `src/why/why-inter.adb` lines 1410 and 1480–1510 in
   `docs/evidence/unbounded-programs/frontend-representation-20261017/toolchain/raw-evidence.tar.gz`.
   Use the complete escape set wherever a short name is checked. Exercise
   the worker rename with a real producer run and keep rejection controls
   for a mismatched qualified name.

2. **The audit omits an input advisory accepted by the native policy.**
   In `scripts/check_evidence.py` lines 1684–1695 and 1783–1790 a
   declaration-site `UNUSED_INITIAL_VALUE` fails even if its exact owner,
   location and text agree. The native checks in
   `src/silver_library_reports.adb` lines 2037–2091, 2374–2375,
   2489–2518 and 2787–2796 support it. The producer distinguishes a read
   that contributes to no export from an entirely unused variable.
   See `src/flow/flow-analysis.adb` lines 1225–1265, 1431–1439 and 1543–1560
   in the same archive and `docs/scalar-procedures-report-capacity.md`
   lines 118–145. Try initializing a function local from `Command`,
   unconditionally assigning zero to that local and returning it.
   Check which warnings the pinned producer emits. Permit the exact
   `unused initial value of "Command"` form only at the owning function
   or publisher input formal with its actual declared spelling. Check
   spelling, site, owner, mode and accompanying claims in negative controls.
   I verified the policy discrepancy and did not execute this proposed case.

3. **The flow breakdown misreports all three retained runs.**
   The task branch of `scripts/check_evidence.py` lines 2091–2105
   bypasses the increments at lines 2390 and 2417. The three summaries in
   `docs/evidence/scalar-workers-619-20261218/records.json` therefore show
   zero `termination_checks` and zero `initialization_checks`. Each
   package report contains one successful `SUBPROGRAM_TERMINATION` for
   Decode and three successful `UNINITIALIZED` records for the out
   parameter and both locals. Those four records are already required.
   Count them after validation, and assert 1 and 3 in
   `tests/test_scalar_worker_audit.py` lines 22–28. Preserve the distinction
   between original recorded summaries and corrected replay output.
   The overall 23 flow and 52 proof counts need no change.

4. **The per-report capacity calculation remains open for #616.**
   `docs/scalar-worker-runtime.md` lines 225–271 gives application work,
   value storage, thread requests and conditional frame subtotals. The
   earlier `docs/evidence/static-tasks-547-20261215/capacity.md` lines
   30–44 and 105–159 assumes at most two nullary procedures and two
   written calls, seven scopes including Main, no task locals and no
   ordinary function. Recalculate or identify a dominating bound for
   three actions, four calls including the function, nine scopes, the
   barrier and queue, formals, locals, warnings, claims, dependencies and
   flow witnesses. Keep the fixed parser storage separate from projected
   file sizes. The ALI word array grew from 40 to 57 slots, and native
   report accounting added two local witnesses and one clean action.
   The missing derivation does not demonstrate an actual overflow.

## Limits of the evidence comparisons

* The scalar readers skip every `EK_FLOW_SCOPE` row, including source
  scopes, in `src/silver_static_task_evidence.adb` lines 709–711 and
  `scripts/check_evidence.py` lines 1318–1320. The mutation generator
  excludes those rows at `tests/scalar_worker_fixtures.py` line 83.
  Removing the function's visibility row or changing its parent in both
  phases leaves every chosen comparison intact. Include the local rows
  in a scope check if visibility is claimed independently.
* The readers compare copies and the common specification dependency,
  with no independent body checksum binding to the original source at
  `src/silver_static_task_evidence.adb` lines 241–262 and 1021 and
  `scripts/check_evidence.py` lines 1389–1405. The retained `worker`
  and `unused` cases have the same specification checksum `fd35abe3`,
  different body checksums `2280fd1f` and `2a372876`, and identical
  sorted GG records. Substituting both package ALI copies together in
  that pair can therefore evade the structural comparisons. At integration
  bind both phases to the same reviewed run and input hashes.
* The Why reader checks the program calls in traversal order, the assignment
  and actual names within the loop, and scalar check labels by owner, rule
  and site. It relies on the producer for the formulas and surrounding
  control flow. For example, in the feeder case's
  `protected_example__gateT__claim.gnat-json`, preserving location label
  1507 and its annotations while replacing range-check call 1509 with
  the Player argument preserves what lines 1665–1678 of the Python reader
  select. Describe these limits alongside the authentic job, faithful
  generation and stable observation premises of `docs/trusted-boundary.md`
  lines 548–591. These examples are deductions from the reader code.

## Review coverage and provenance

I inspected the changed admission, worker inventory, native ALI and report
policies, independent audit, catalogue, samples, tests and runtime evidence.
The new route branches after common source and arithmetic accounting. It
requires three protected actions, a full-domain call-free function and two
different task roles completed in declaration order. The worker binds a
single receiver, a distinct request and result, the entry write, the
function call and publication. The older one- and two-action task route
continues below the branch. The feeder has a single call and the computing
worker has three. The comment at `src/silver.adb` lines 651–652 still
describes one direct call per worker.

I verified the SHA-256 digests of all 52 distinct compressed-fixture payloads
after decompression. All three cases' support, configuration and project
inputs agree with their corresponding source files. The sample matches the
feeder case. Both runtime inventory entries match the corresponding retained
proof run IDs and all eleven input digests. For both declaration orders the
three application files total 1,802 bytes, the application ALI dependency
rows agree with the inventory and the phase copies agree. Each of the four
proof ALIs carries 27 RR rows and `P DB LC TF GP ES`.

I inspected the pinned GNAT runtime source for entry submission, service,
task-lock handoff, completion recheck and wakeup against the linked-code
description and comparison script. Under the synchronization and storage
premises, the caller's live pointer and result survive queueing and a delayed
wake. An early wake does not bypass the completion test. Publication
requires a fresh acquisition even if copy-back preceded feeder unlock.
The immediate and queued selected frame sums both give 1,728 bytes.
These are example subtotals. The argument requires sufficient stack for
each calling thread and allows indefinite delay.

This was a fixed-object inspection on Linux x86-64 with shell affinity to
guest CPU 6. The requested review setting was GPT-6.3 Astra Max. Runtime
model, effort and token cost were unavailable for independent confirmation.
I ran no build, proof, test suite or executable and did not regenerate
linked-code evidence. No review of the separate Lean work, subsequent fixes
or integrated checkpoint is implied. The owner retains the merge decision.

The review ran from 00:35:04 to 00:42:28 UTC on 2026-12-19 (444 seconds).
