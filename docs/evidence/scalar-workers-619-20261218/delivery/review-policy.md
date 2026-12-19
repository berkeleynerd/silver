# Independent review of scalar worker report policy and delivery

I reviewed #615 and #619 at `3e896f033a0bc0d80877fb7cdcc76867c0a14a32`
against `9b36cab0f353ed470243b3840a7e240880746dcd`, with the supplied
`proof/Silver/ScalarWorkerDelivery.lean` snapshot whose SHA-256 is
`b8cba91ff95e928a5097ecabb8aa138b5af58a7004b2dd62fb00d05b9862cf1b`.
**Changes requested** for the diagnostic source correspondence below.
I found no concrete unsafe native admission. Subsequent edits and any
integrated validation are outside this review. The owner retains the
merge decision.

## Diagnostic source correspondence

`src/silver_library_reports.adb` lines 2365–2375 select the exact scalar
input message for `UNUSED_VARIABLE` and the formal advisory path for
`UNUSED_INITIAL_VALUE`. In `proof/Silver/StaticTaskPolicySource.lean`
lines 181–197, `inputCode` renders the two new helpers. The selecting
branch lies inside the interval [131833, 137343) supplied by
`policy_text%` and `policy_chars%` at lines 862 and 907. I extracted
that interval from the target source. Both macros copy the same source
slice according to `StaticTaskPolicyPieces.lean` lines 14–25.

Consequently an equal-length change in the scalar arm can still satisfy
`shared_exact` after rebuilding the source literal. The equality checks
the join, leaving this decision unconstrained. SPARK's executable and
text-model checks share `Diagnostic_Message`. Their agreement provides
no independent check of that decision. Render the selecting predicate,
rules and exact message path with the source recipe and connect the
selection to `ScalarWorkerPolicyRecords.Advisory.formal_iff` lines 24–46.
Include both rule spellings, declaration ownership and the non-scalar
fallback. A focused check should demonstrate that changing the selection
breaks the correspondence result.

## Producer assumptions and limits

- `ScalarWorkerPolicyPrinted.lean` lines 41–49 require the external
  producer to supply `Different (printedNames unit s)` for the seven ALI
  owners. `ScalarWorkerPolicyIdentity.lean` lines 85–96 derive uniqueness
  after a successful library scan. The forward argument takes it as a
  premise. `ScalarWorkerPolicyWidths.lean` lines 107–126 establish distinct
  spellings for the three objects. I found no collision. The existing
  convention in `StaticTaskProjection.lean` line 182 and
  `docs/trusted-boundary.md` lines 675–705 allows distinct external
  spellings as a producer premise. Explicitly apply it to this owner set,
  or derive it from fresh declarations, lowercase identifier spellings
  and the uppercase `T__` and `TK` markers.
- `ScalarWorkerDelivery.lean` lines 37–39 and
  `ScalarWorkerPublication.lean` lines 42–46 and 116–119 separately
  compare the multisets of obligations and keys. Exchanging the keys on
  a Publish and a Decode obligation preserves both comparisons.
  `accounted` proves source refinement and validity of the obligation,
  coordinate bounds and key presence, with coverage or elimination for
  each source index. The exact pairing of each formula to its reported
  location still depends on the producer mapping stated in
  `docs/trusted-boundary.md` lines 571–575. Keep this distinction explicit
  when describing that theorem.
- `Observation.printed` requires `Decoded.available`, including the
  shared JSON status `common`. The producer also supplies valid normalized
  warnings, worker checks and arithmetic records in
  `ScalarWorkerPolicyRecords.Faithful` lines 68–77. The equivalence with
  the scalar reader operates on decoded records. The ALI argument
  separately derives the scanner result from the printed physical rows.
  The graph omits scope reconstruction and agreement of the shared
  specification checksum cannot authenticate a package body.
- `ScalarWorkerDelivery.delivered` lines 112–139 starts with finite
  decline and successful scalar dispatch. `ScalarWorkerInspectBridge`
  lines 21–52 supply dispatcher equality separately. I inspected the
  conditional delivery theorem. This review makes no claim of an
  integrated physical fallback theorem of the kind in
  `StaticTaskDelivery.lean` lines 98–116.

## Correspondence checked by inspection

I traced the task order, local declarations, timing, package and Main
views through `ScalarWorkerPolicyBound` lines 43–88 and 120–163,
`ScalarWorkerPolicyViews` lines 82–110 and 206–232, and
`ScalarWorkerPolicyContext` lines 24–55 and 132–147. In either
declaration order, `ScalarWorkerPolicyWorker` lines 27–40 relates the
target table to the calls. `ScalarWorkerPolicyTable` lines 51–75 and
87–99 require both Effects and AoRTE premises for each of the entry,
function and publishing procedure. I compared the rules with
`src/silver_static_task_reports.ads` lines 61–94, its body lines 34–166
and `src/silver_library_reports.adb` lines 2897–2909 and 3096–3126.
The earlier one-target case remains covered by the ordinary cell and
direct-reference arguments.

I compared the ALI row, operand, identity, export and width proofs and
`StaticTaskGraphSource` with `src/silver_static_task_evidence.adb`
lines 610–800, 813–822 and 910–984. The task instance, direct calls,
dependencies, single locking representative, globals, queue and object
checks agree by inspection. I also checked the unordered triples, first
acquisition, widths of 37, 38, 39, 40 and 56 words, saturation at 57
and the paired phase scans.

`ScalarWorkerPolicyPipeline` lines 20–54 and 74–92 connects the active
report inputs and four ALI paths to the checks. `ScalarWorkerPipeline`
lines 76–125 and 218–241 ties generated coverage, allowed eliminations
and worker duties to the same job. Under the tool contract, stable
workspace and faithful issuance, `ScalarWorkerPublication` lines 91–135
and `ScalarWorkerDelivery` lines 92–139 establish a request to publish.
Successful publication I/O, physical scheduling fairness and an
unconditional solver time bound remain outside that result.

## Retained evidence

I decompressed and verified the SHA-256 of all 52 distinct payloads
referenced by `docs/evidence/scalar-workers-619-20261218/records.json`.
Each case has eleven inputs and fifteen reports. I inspected the ALIs,
Main and package SPARK reports and the run summaries.

| Order or variant | Retained run | Package claims | Arithmetic check in the package body |
| --- | --- | ---: | --- |
| Feeder first | `20261218T210843-2ab7e12486ca` | 11 | Claim range at 23:22 |
| Worker first | `20261218T233522-d3a95f4d1e14` | 11 | Claim range at 23:22 |
| Unused inputs | `20261218T233432-8c79b6b4acd0` | 10 | Decode overflow at 29:28 |

All six ALI phase pairs agree byte for byte. Main has one Effects claim
with no premises and no proof, flow or warning rows. Each package has
four flow successes, five proof checks including ceiling and termination
at both declaration sites, and six computing-worker dependency tokens.
Only the unused case has warnings, both `UNUSED_VARIABLE` at the Player
and Command declarations in the specification at 6:24 and 12:21.
These retained direct proof controls corroborate the cases listed.

This was a read-only inspection on Linux x86-64, with commands and
descendants pinned to guest CPU 2. I ran no compiler, build, test, proof
or managed validation. The assigned tier was GPT-6.3 Astra Max. Runtime
model confirmation and usage telemetry were unavailable.
The inspection ran from 00:50:05 to 00:55:07 UTC on 2026-12-19 (302 seconds).
