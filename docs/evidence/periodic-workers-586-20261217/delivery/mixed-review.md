# Independent review of the periodic worker reference scan

**Disposition for #594 under #589 and #420.** The repair addresses the
combined-list proof gap identified in finding 1 of the earlier
`policy-review.md`. I found no remaining discrepancy in the decoded
reference decisions or their use in periodic delivery, and no native
behavior change in this repair. Complete source and native audit evidence
remains outstanding for this review. This disposition covers only the
reference finding in draft #593.

I reviewed `b480d99d1cd1b22412b75281999c23faaa9199a0` on Linux x86-64
against `41843ea1b70f489bac6294a0186ce6b3fb9e9937`. The earlier review
pin was `493712dde1aa94aecd8eadd0249102a48153a45f`. The mixed proof
landed in `ee0d15e065`, the driver integration in `5fe1d2ea7a` and the
explanation in `b480d99d1c`. Line numbers below refer to the review
target. Lean filenames are under `proof/Silver/`.

## The two original lists

- In `src/silver_library_reports.adb` lines 1066–1096, 1201–1228 and
  1753–1791, only a package with one worker and nonzero period enables
  time dependencies. Each time operation has its own entity identity
  even though `Task_Owner` maps all five to `Other`. The ordinary edge
  uses the declared worker target. The extra permission is confined to
  worker one and a time entity. No permitted target has a runtime
  postcondition. The common predicate check rejects unknown tokens and
  Post on this route, as in `StaticTaskReferences.lean` lines 80–95.
  The decoded `Predicate` type has only Effects and AoRTE.
- The native checks at lines 2739–2771, 2783–2842, 2897–2949 and
  3062–3081 use a fresh table for each claim. An empty table satisfies
  the conditional coverage clause, but an empty worker array separately
  fails the first-member test. The set scan rejects a second occurrence
  of the same entity and token. Its final test requires Effects for the
  action and all five time operations, with AoRTE additionally required
  for each under an AoRTE claim. The individual permission check excludes
  every other target. This agrees with the raw path at lines 3817–3826,
  4156–4175, 4210–4220 and 4250–4266.
- I compared the concrete scope, token, coverage, insert and list
  renderings in `StaticTaskReferences.lean` lines 355–535 with those Ada
  branches. The periodic clauses at lines 403–404 and 469–471 are fixed
  fragments. `StaticTaskPolicySource.lean` lines 315–396, 501–576 and
  605–619 place the declarations and policy fragments in the source
  comparison and identify the direct-target operands. The semantic
  check for the two fixed clauses is now in `PeriodicReferences.lean`
  lines 15–124 and 175–213. Its duplicate key retains the operation
  itself. Treating the Post bit as false is valid on every permitted
  target. A disallowed target still fails permission even if its
  intermediate set row differs. The protected-object guard follows from
  `src/silver_static_task_reports.adb` lines 28–46 for valid task inputs.
- `PeriodicReferences.lean` lines 126–168 and 215–260 prove the scan
  result for arbitrary input order. Exactly six or twelve distinct
  cells are required. An all-time list omitting the action, an
  action-only list, an extra AoRTE token under Effects, a missing
  predicate under AoRTE and a duplicate replacing a missing cell each
  fail. Lines 262–316 reconstruct the list up to permutation, keeping
  even illegal task targets in the action projection. Lines 318–384
  separate the fifteen time edges by the **originating claim**, so an
  Effects edge cannot make up for a missing copy under the other claim.
  `decoded_iff` relates the original decisions in both directions to
  the two decoded worker checks and timed permission and table checks.

## Driver and assumptions

`StaticTaskProjection.lean` lines 35–76 and 86–110 retain the original
lists and check the projected columns at the job's package path.
`Split` requires the action entry for each worker role and preservation
of the entire keyed external multiset. It permits reordering and does
not assume either scan succeeds. Claim uniqueness and coverage follow
from `Dispatch.visit_iff` in `StaticTaskDispatch.lean` lines 119–158
and `Accepted` in `StaticTaskPolicy.lean` lines 156–179. A warning can
remove the action's own Effects claim while worker dependencies remain
mandatory. `assessed_mixed` at lines 364–378 of the projection uses
both parts of `Split`, the usable package flags and the exact worker and
action counts to recover both original scans.

The equivalence covers the reference checks. Other report checks still
apply. Bare flags do not constrain an unrelated `mixed` field.
`PeriodicDelivery.lean` lines 37–46 and 69–91 use the same observation,
source worker, package input and proof invocation. Faithful issuance
supplies `Printed.split` and the expected producer records through
`StaticTaskDelivery.lean` lines 24–33 and `StaticTaskProjection.lean`
lines 114–153. This is the documented normalized-record premise in
`docs/trusted-boundary.md` lines 549–557 and `docs/periodic-workers.md`
lines 137–146. Raw-byte and executable policy correspondence remain the
separate SPARK contracts in `src/silver_library_reports.ads` lines
49–62 and 124–129.

For other claim owners `Mixed.other_owner` denies every reference.
`PeriodicPolicy.lean` lines 76–99 also reject a time edge keyed to
another owner. Main, ordinary packages and two-worker packages have no
timed projection under lines 16–18 and 122–156. The existing direct
action checks remain in force. The zero-period restriction in
`StaticTaskDelivery.lean` lines 64–70 and `PeriodicAccepted.lean` lines
146–154 keeps the ordinary theorem on the untimed route.

## Review record

I read the focused Linux log `semantics-refs-02.log` and the provisional
`api5.log`. Both report passing focused checks and axiom audits. I
compared the current focused copy of `PeriodicReferences.lean` and the
provisional copies of that file, `StaticTaskProjection.lean` and
`PeriodicDelivery.lean` with the reviewed Git blobs. They match. The
provisional run used earlier certificate inputs and cannot establish
complete correspondence for the target. I ran no build, test or proof.
No issue, Git or publication action was taken.

Selected GPT-6.3 Astra, Max effort. Runtime confirmation, token counts
and cost were unavailable. Read-only commands used guest CPU 7.
First observation 2026-12-17 01:57:48 UTC. Recorded 2026-12-17 02:07:27 UTC.
Elapsed time was 9 minutes 39 seconds.
