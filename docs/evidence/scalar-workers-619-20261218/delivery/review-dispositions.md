# Independent disposition review of #615

**All requested repairs are addressed at `aee356e463a723beb65548bddbe0a425ff9f7108`.**
I found no new blocker in the proof and report policy under the stated
producer, storage and runtime assumptions. One stale comment remains at
`src/silver.adb` lines 651–652. The feeder has one direct call and the
computing worker has three. This comment has no effect on the checks.

I used base `9b36cab0f353ed470243b3840a7e240880746dcd` and the following
earlier review targets. The verdict concerns the assigned commit only.
Physical admission, regression review and integrated validation are separate.

| Earlier review | Target |
| --- | --- |
| Native | `020b54e3c16cd554b73b3703290a2193de98aced` |
| Native follow-up | `3e896f033a0bc0d80877fb7cdcc76867c0a14a32` |
| Execution | `ac9b8dc5402ffa97f6a7533c5c5d158e1b93c475` |
| Policy | `3e896f033a0bc0d80877fb7cdcc76867c0a14a32` with the supplied `ScalarWorkerDelivery.lean` SHA-256 `b8cba91ff95e928a5097ecabb8aa138b5af58a7004b2dd62fb00d05b9862cf1b` |

## Proof and policy repairs

Lean file names below are relative to `proof/Silver/`.

1. **Generated ceiling condition.** `ScalarWorkerDuties.lean` lines
   105–113, 147–166 and 188–199 now use 97 ≤ 97 for the generated
   condition. I inspected all six retained worker Why files. Each
   `VC_CEILING_PRIORITY_PROTOCOL` uses `System__priority.last` on both
   sides, as required by `scripts/check_evidence.py` lines 1620–1645.
   The separate nominal bound is 48 ≤ 97. The acquisition witness
   requires a free lock, unchanged store and locals, and a logical
   priority change from 48 to 97. This carries no Linux priority or
   scheduling fairness guarantee.
2. **Diagnostic source selection.** `StaticTaskPolicySource.lean` lines
   181–277, 455–518, 725–753 and 965–1044 render the entire
   `Diagnostic_Message` selector in the interval [131105, 134835).
   The next copied interval now starts at 134835. Both rule names,
   the scalar branch, non-scalar fallback, formal mode and ownership
   checks, and message leads are represented. I compared them with
   `src/silver_library_reports.adb` lines 2031–2091, 2339–2393,
   2489–2518, 2597–2628 and 2776–2807 and the bound views in
   `src/silver_static_task_reports.adb` lines 68–126.
   `ScalarWorkerPolicyChecks.lean` lines 51–84 and
   `ScalarWorkerPolicyRecords.lean` lines 21–54 share the rule and
   message definitions. `Advisory.formal_iff` requires the corresponding
   input in the specification at publisher slot 2 or helper slot 3,
   original spelling, exact message, unknown status and no suppression.
   I inspected the saved `negative-notice/Strong.lean` control and
   `strong2.log` with exit 0. Its `swapped_cannot_match` excludes the
   selector with the two rule atoms exchanged. This checks the curated
   text and its reviewed interpretation. Common decoding remains trusted.
3. **ALI owner identity.** `ScalarWorkerPolicyNamesMembers.lean` lines
   32–168 and 182–248 carry action freshness from the original checks
   through membership and packed preservation. The object facts in
   `ScalarWorkerPolicyWidths.lean` lines 107–126 and 134–162 separate
   the singleton and two workers. In `ScalarWorkerPolicyNames.lean`
   lines 22–119, ASCII folding excludes uppercase K and T from the
   original names. The TK and T__ markers distinguish the worker and
   action groups. Qualification makes the helper longer than the unit.
   Within-group identity follows from the original distinct names.
   `ScalarWorkerPolicyPrinted.lean` lines 40–47 and 132–147 derive
   `Different` via `a.printed_distinct host` for both scans. No owner
   uniqueness premise remains in `Printed`. The reverse argument in
   `ScalarWorkerPolicyIdentity.lean` lines 85–114 remains consistent.

## Native audit and capacity

* **Name escaping and advisories.** `scripts/check_evidence.py` lines
  1504–1514, 1532–1541 and 1658–1663 escape bool, int, real, unit,
  result and string in short names. I inspected the saved `why-result`
  run `20261219T004406-bc8e96dbe067` with `result__` in module
  `Protected_example__workerTK__result`. Lines 1784–1794 check both
  advisory forms. The saved `why-flow` run `20261219T004454-d84e703383fd`
  has `UNUSED_INITIAL_VALUE` for Player at 6:24 and Command at 12:21
  in the specification and two separate ineffective body initializers.
  The retained unused variant has `UNUSED_VARIABLE` at those same
  declarations. I inspected the controls in `tests/test_scalar_worker_audit.py`
  lines 22–30 and 55–83 and `tests/test_static_task_execution.py` lines 91–131.
* **Counters and cross-reference.** Lines 2094–2108 of the audit
  count validated positive witnesses. All three retained runs have
  one termination and three initialization records, with 23 flow and
  52 proof checks overall. I recalculated all 52 distinct decompressed
  payload digests in `docs/evidence/scalar-workers-619-20261218/records.json`.
  All matched. The only changes to that index since the native review
  are the six counters. I recalculated the digest of each index and
  verified `docs/evidence/scalar-worker-runtime-616-20261218/records.json`
  lines 4–5. The current digest is
  `530b254d73fdc672727676e30710abd8972322d393ef94e738d5c9a21d8178f0`.
  The historical digest is
  `f46f646181703bc64e1c9b5752474c29ad96205d9a8d76da1e9e66290c4529c1`.
* **Capacity.** I checked `docs/evidence/scalar-workers-619-20261218/capacity.md`
  lines 18–45 and 50–113 against the inherited allowances and native
  selectors at `src/silver_library_reports.adb` lines 2093–2117.
  The projected application report sum is 85,960,591 + 25,088 +
  163,840 + 25,088 + 2,691,072 + 864 = **88,866,543 bytes**.
  This includes four calls, two workers, four declaration checks,
  four flow rows for each of eight objects in nine scopes, and nine
  dependency tokens. Spare capacity is 179,568,913 bytes. Six projected
  reports total 178,781,662 bytes. The repeated source names fit the
  derived word bounds. The 56-field maximum, overflow slot and two
  tail words give 242,608 bytes of ALI word payload plus metadata.
  Raw proof trees, storage, stack and prover resources remain separate.

## Non-vacuity and scope of the result

`ScalarWorkerPipeline.lean` lines 76–124 and 218–279 require refinement
or external sound elimination at every original position and a permutation
of 21 structural duties. `model_contract` witnesses the tool contract for
a supplied reading with every original occurrence indexed, no eliminations
and the original transition relation. `ScalarWorkerPolicyTable.lean`
lines 51–99 and `ScalarWorkerPolicyWitness.lean` lines 83–139 give
canonical claims and the flow and worker witnesses. I compared these with
both retained task orders and the unused case. The package has 11, 11
and 10 claims respectively and six computing and three feeder dependency
tokens in each case. Main has one Effects claim with no premises. I found
no contradictory requirement in those comparisons. A closed instantiation
of the full physical reading and producer is outside `model_contract`.
See `docs/assurance.md` lines 301–310 on #542.

`ScalarWorkerSourceDelivery.lean` lines 28–59 and 73–95 now connect the
physical result after finite decline to the conditional delivery argument.
`ScalarWorkerDelivery.lean` lines 28–50 and 92–139 and
`ScalarWorkerPublication.lean` lines 23–45 and 91–135 require the original
job, faithful issuance and stable workspace. The separate permutations of
obligations and keys preserve multiplicity and still admit exchanged
locations. Formula-to-location pairing depends on faithful translation.
`ScalarWorkerPolicyRecords.lean` lines 24–32 and 68–99 operate on decoded
records. Common classification and exact nonformal warning messages,
worker and arithmetic status, JSON and coordinate decoding remain essential.

I checked these qualifications against `docs/trusted-boundary.md` lines
548–602. Agreement of the ALI phase copies and specification checksum
cannot authenticate the body. The graph skips scope parentage rows.
The Why comparison selects labels, call order, operands and targets.
Full formula and control-flow translation remain producer responsibilities.
Solver completion, fixed-library proof, compilation, runtime synchronization
and adequate storage are external premises. A request to publish leaves
successful publication I/O to the environment.

## Review record

This was read-only source and saved evidence inspection on Linux x86-64
with commands and descendants pinned to guest CPU 6. I ran no build,
test, proof, application or managed validation. No merge or publication
was performed. The assigned tier was GPT-6.3 Astra Max. Independent
confirmation of runtime model and effort, token usage and cost were
unavailable. Native validation time is inapplicable.
Review began at 01:04:15 UTC and ended at 01:09:33 UTC on 2026-12-19
(318 seconds elapsed).
