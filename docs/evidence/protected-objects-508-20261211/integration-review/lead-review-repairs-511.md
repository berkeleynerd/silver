# PR #513 independent review of the #511 report repairs, 2026-12-12

I reviewed the seven-file change from `51cef16b2f8d8dfd04521811f0a911d09d9ddd42`
through `2afd2cf311d84140e043490e01760a1c56486772` in `tmp/pr513-repair-511`,
including `43513bf084`. This review covers findings 2–4 in
[the native review](lead-review-native-417.md). The three original cases are
addressed. **One residual ownership case merits verification before claiming
complete protected-site coverage.** I found no new reason for a valid
protected program or its genuine producer evidence to be rejected by these changes.

## Residual in finding 2

In the retained `unused` fixture, the package report's sole range check is
at `protected_example.adb` line 7, column 29 under entity 3,
`Protected_Example.Counter.Increment`. At the very same coordinates in
`protected_example.ads` the first `0` in the private declaration
`Value : Integer range 0 .. 100 := 0;` belongs to the protected object's
constraint. The initializer is at column 41.

In a copy, change just the proof record's file to `protected_example.ads` and
entity to 4 (the package). For the independent reader, mirror the file and
logical owner `Protected_Example` on that SARIF result. Leave the coordinates,
classification, message, counts, summary and ALIs untouched. By inspection
both readers can accept this relocated check. I sent this case to the lead for
independent reproduction. I did not execute it.

* `src/silver_library_reports.adb` lines 2208–2253 exclude ordinary owners
  from protected operation bodies and the Integer initializer ranges supplied
  by `src/silver_application_report_metadata.ads` lines 81–84. The remaining
  specification positions are available to ordinary owners. This includes
  private bounds and Boolean literals.
* `scripts/check_evidence.py` lines 1307–1336 use the corresponding set of
  Integer initializer points. SARIF owner comparison cannot recover the
  original owner when both artifacts carry the same wrong file and owner.

This is an evidence inconsistency under the source-ownership requirement in
`docs/protected-objects.md` lines 336–348. It requires changing the site as
well as the owner. No genuine dynamic check on a static Boolean literal or
static bound was demonstrated. To reject such records, exclude the protected
specification region from the ordinary-owner branch using the existing
`In_Protected_Spec` predicate and an independently supplied spec span in
Python. Keep the narrower singleton check and the ordinary package region
outside that span. The unchanged-coordinate mutation above is a focused
regression candidate.

## Original findings and controls

* **2. Numeric owner.** A change of entity alone to `Step`, the package or
  another action fails the source-span check. The converse check still
  restricts a protected operation to its own physical completion and a
  singleton to the eligible Integer initializer. The bounded, policy and raw
  paths use the same `Application_Check_Site` at native lines 2484, 2352 and
  3691. The Python audit now matches each protected-application proof and
  required flow witness by its SARIF logical owner as well as diagnostic and
  multiplicity (lines 1372–1375, 1461–1471 and 1522–1525). In the retained
  `long_identifiers` case the SARIF and SPARK entity names preserve the same
  uppercase suffixes. The separately printed ceiling message changes case.
  Its quoted Ada name retains the earlier case-insensitive comparison.
* **3. Required flow sites.** Native lines 1254–1274, 1859–1928, 2026–2142
  and 3480–3524 bind termination to the owning function and initialization
  to the matched `out` formal in the owning procedure's slice. The package
  adapter retains spec name offsets, including explicit formals. Main-local
  offsets use the Main unit. The extra checks apply to protected bundles.
  Each flow record must pass the policy in addition to the per-owner witness
  counts (lines 2447–2449 and 6403–6416). The raw/bounded congruence argument
  already compares decoded coordinates, entities and initialization indices
  (lines 5312–5330 and 5445–5454). Python lines 419–449, 1002–1005 and
  1168–1219 use qualified declaration and formal keys. The retained #508
  `mailbox-production-in-io` records place `Snapshot.Result` and
  `Snapshot.Occupied` at distinct columns 24 and 46 on spec line 13.
* **4. Retained ALI calls.** Native `silver_protected_report_evidence.adb`
  lines 113–123, 149–204, 262–321 and 782–797 and its spec lines 38–69
  reject any nonempty action or package elaboration row. This agrees with
  the call-free elaboration and action grammar. Retained runtime targets
  must belong to the row owner's direct operations. Main, package procedures
  and Main-local procedures have separate identities. Functions cannot own
  runtime operations and acquisition belongs to Main. The driver passes
  `Main_Own_Direct_Uses`, excluding callees' effects. The probe now selects
  both argument modes as the driver does. Python lines 464–550, 677–713 and
  815–818 use explicit physical-unit inventories and reject unknown targets.
  The `production_same_name` ALI distinguishes the protected and ordinary
  `Increment`. The `dead_direct` ALI retains a lock without the eliminated
  direct action, while `production_dead_chain` has no retained edge out of
  `Later`. Neither requires equality between the written and retained edges.

One limit on wording remains. Native `Local_Edge` and Python lines 522–528
check scope, kind and order of calls to closed Main-local routines. They have
no per-caller inventory of actual local targets. A fabricated edge from Main
to an unused local is therefore possible. Locals cannot call into the package
or acquire this lock, so that case does not bypass the repaired runtime-owner
or ceiling checks. The fixture helper in `tests/test_protected_reports.py`
lines 29–85 covers the retained counter variants. It supplies no argument
shell or local runtime caller. Those combinations were reviewed in source.
The SARIF-only mutation deliberately invokes just the Python reader.

## Review scope and evidence

I inspected the retained Linux x86-64 records and the lead's
[paired test log](lead-511-paired-1.log) for `20261212T222929-9b0b85cb2c00`
(30 methods passed), and the [before](lead-report-mutations-before-corrected.log)
and [after](lead-report-mutations-after.log) mutation logs. The lead owns
execution and disposition. The trusted GNATprove generation premise still
applies. This review excludes #509, the public Lean join and final approval.

| Reviewer and selected role | Runtime confirmation | Result and resources |
| --- | --- | --- |
| Codex `review_repairs_511`, independent critical review, Astra Max per AGENTS.md | The live catalog lists GPT-6.3 Astra and GPT-6.2 Sol as latest. The subthread reports the GPT-6 family only. Exact runtime model and effort unavailable. | Reviewed findings 2–4 and escalated the residual spec case. Observed UTC interval 22:33:02–22:36:47 or longer, with source and fixture inspection on CPU 0. No build, proof, test or mutation run. Total elapsed time, tokens and cost unavailable. |
