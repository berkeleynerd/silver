# PR #513 native admission and report review, 2026-12-12

**Disposition — changes required.** The native reader accepts a hidden Boolean
name as a component literal. The report checks also leave three evidence gaps.
These findings apply to `51cef16b2f8d8dfd04521811f0a911d09d9ddd42` compared
with `cccc4f73593ec6b45319c75716618d24f3fe9fd8` for #417 (#508–#511 and
#514). A subsequent checkout advance to `4903f0738d` changed only
`proof/Silver/ScalarWorkerPackageCompletion.lean`, outside these findings.

This was a bounded independent static review of the original source, selected
proofs and existing Linux x86-64 producer records, including decompressed
fixtures under `docs/evidence/protected-call-reports-511-20261211`. Proposed
mutations below are deductions from the policy code. The lead owns independent
verification, disposition and follow-up. I did not run a compiler, prover,
test suite or report mutation, edit implementation files, or publish anything.

## 1. Blocking admission issue in #509

The following declarations specify a case for independent verification.

```ada
package P is
   pragma SPARK_Mode (On);
   protected Box is
      function Get return Boolean;
   private
      True : Boolean := False;
      Flag : Boolean := True;
   end Box;
end P;
```

```ada
package body P is
   pragma SPARK_Mode (On);
   protected body Box is
      function Get return Boolean is
      begin
         return Flag;
      end Get;
   end Box;
end P;
```

```ada
with P, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   B : Boolean := False;
begin
   B := P.Box.Get;
   if B then Silver_IO.Put_Line ("T"); else Silver_IO.Put_Line ("F"); end if;
end Main;
```

The first component hides the predefined literal. Ada RM 3.8(10–12)
restricts uses of components inside the type declaration.
`docs/protected-objects.md` lines 62–74 specifically require the visible
predefined literal and order-independent component values.

* `src/silver_output_profile.adb` lines 9900–9914 and 10110–10173 allow the
  identifier and record hiding. Lines 10273–10287 and 10621–10628 retain the
  first Boolean binding, marked known with value False, in the next frame.
* Lines 5424–5427 accept the binding ahead of the literal check. Lines
  9995–9996 read its known value. `Component_Literal` lines 10565–10567
  tests just the spelling and end offset. The second initializer therefore
  passes despite denoting another cell. An earlier exported
  `True : constant Boolean := False;` in place of the first component
  independently demonstrates the nonliteral case with a package constant.
* `proof/Silver/ProtectedComponentLiteral.lean` lines 26–42 proves the token
  test. `ProtectedComponentInitialValues.lean` lines 141–176 follows evaluation
  in the current environment. Neither establishes that this token denotes
  the predefined literal.

Check actual visibility when accepting a Boolean component initializer.
Preserve legal uses of a shadowing identifier elsewhere. Update the matching
reader, semantic proof and source correspondence, then cover both Boolean
values, mixed case, earlier cells, exports and ordinary visible literals.

## 2. Wrong numeric proof owner in #511

**Material, at least medium.** In the retained `unused` case the package
report has one `VC_RANGE_CHECK` at `protected_example.adb` line 7 column 29.
It belongs to entity 3, `Protected_Example.Counter.Increment`. Change only
`proof[0].entity` to 6 (`Step`) or 4 (the package).

`src/silver_library_reports.adb` lines 2181–2208 and 2436–2455 check the
body span when the claimed entity is a protected operation. An ordinary
entity takes the final branch accepting either package file. The independent
reader in `scripts/check_evidence.py` lines 1253–1293 has the same
asymmetry. Its ordinary SARIF diagnostic key omits the owner at lines
1324–1328 and 1411–1424, so the original SARIF owner does not catch this
substitution. The existing `wrong_numeric_owner` control in
`tests/test_protected_reports.py` lines 199–230 uses another protected
operation and exercises only the guarded branch.

Require a protected-body check to name the operation owning that source
span, and a private initializer check to name the singleton. Compare those
SARIF owners independently. Cover both substitutions above. This follows
`docs/protected-objects.md` lines 336–348 and
`docs/protected-objects-report-capacity.md` lines 86–89.

## 3. Required flow witness locations in #511

**Medium.** `docs/protected-objects-report-capacity.md` line 88 requires
the actual owner, formal and original location. In `unused`, the getter's
termination success is at spec line 5 column 16. The output initialization
for `Snapshot.Result` is at line 10 column 24. Exchange the two locations,
keeping the entities, filenames and messages intact. Change the same
locations in SARIF for the independent reader.

The entity table uses `Declaration_Site`, but the flow witnesses themselves
only need positive coordinates in `src/silver_library_reports.adb` lines
2030–2070 and 2079–2117 and `scripts/check_evidence.py` lines 1139–1183.
The exact witness counts at native lines 6359–6364 do not bind the records
to these sites. Use the source function name and the matched formal's
defining position, respectively. Include incorrect positive line and column
controls in both readers.

## 4. Direct edges from a protected action in #511

**Medium.** In both copies of the `unused` package ALI, the row
`GG EK_DIRECT_CALLS protected_example__counterT__increment 0` can be changed
to `GG EK_DIRECT_CALLS protected_example__counterT__increment 1 silver_io__put_line`.
The source has no such call. This contradicts the required call-free action
and direct-edge audit in `docs/protected-objects.md` lines 130–134 and
282–287 and `docs/protected-objects-report-capacity.md` lines 86–90, 109–121.

`src/silver_protected_report_evidence.adb` lines 113–119 and 257–285
accept the runtime symbol above `Runtime_Base` without checking its owner
and discard it. The `Source_Bound` predicate in the spec at lines 27–40
only receives retained package calls and locks. The Python reader at
`scripts/check_evidence.py` lines 501–510 ignores unrecognized symbols
outside the package and Main prefixes, so even `other__anything` would
pass there, unlike the native reader. Both should reject a nonempty
protected-action row, limit runtime symbols to the owner's actual direct
operations and reject unknown targets. Preserve the documented ordinary
edge elimination and the distinct locking rows for eliminated direct calls.
This is an evidence inconsistency. The source reader separately excludes
blocking calls within an action.

## Scope checked and remaining assurance

* The source resolver separates legal callers, prevents action calls and
  excludes protected operations from ordinary function resolution
  (`src/silver_output_profile.adb` lines 1008–1019, 1079–1149, 7830–7848).
  The getter path checks the full return range and resets scalar facts.
  Ordinary call handling records actual reads and writes, checks pairwise and
  hidden-state aliases, and propagates transitive effects (lines 7996–8075,
  10769–10816, 10987–11043, 11194–11288). The action's `No_Effects` leaves
  invalid-argument rejection to the caller. These checks are consistent with
  the selected reader controls in `tests/test_protected_object_readers.py`.
* `src/silver.adb` lines 139–148, 185–235, 289–346, 559–568, 619–629, 659,
  679 and 757–760 distinguish original siblings from the indexed snapshots
  and recheck the Ravenscar configuration. `src/silver_application_report_metadata.ads`
  lines 234–248 and `scripts/check_evidence.py` lines 809–817, 861–864,
  917–918, 963–966 agree on the 64-byte cutoff and `pkg_unit` alias. No
  further stem discrepancy surfaced in the selected paths. Existing long-name
  controls have their own inputs and host-file component limits still apply.
* The receipt closes edges backwards over earlier declarations, compares
  phase-one and final files and uses the Main work order independently of the
  ceiling proof list. The retained `dead_direct`, `dead_wrapper` and
  `production_dead_chain` ALIs illustrate why the ordinary and locking
  edges differ. The producer's faithful generation remains an explicit
  premise under `docs/trusted-boundary.md` lines 34–46.
* `proof/Silver/ProtectedLockGraph.lean` lines 58–137 proves the depth and
  priority results over the metadata graph. I found no downstream import
  or use of those theorems under `proof` at the reviewed commit. The
  `Assess` postcondition in `src/silver_protected_report_evidence.ads`
  lines 62–69 equates the answer to assessment of its own receipt. The
  complete source-to-execution, automatic-discharge, tool and report
  correspondence argument remains a delivery dependency, consistent with
  `docs/assurance.md` lines 164–184. No complete native or Lean assurance
  result is claimed here.

## Round record

| Reviewer | Selected role | Runtime evidence | Intended result | Achieved result | Resource evidence |
| --- | --- | --- | --- | --- | --- |
| Codex `review_native_417` | Astra Max independent critical review under AGENTS.md | GPT-6 family reported to subthread. Exact live model and effort unavailable locally. | Pre-integration static review of admission, action summaries, ceiling and report checks, and #514 | Four issues escalated for verification. Remaining integration dependency identified. | Observed UTC interval includes 22:20:15–22:24:44 on 2026-12-12, at least 269 seconds. Full elapsed time, tokens and cost unavailable. No native toolchain execution. Read-only fixture inspection pinned to CPU 2. |
