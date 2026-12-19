# Independent review of scalar worker execution and proof obligations

I reviewed #615 and #618 at `ac9b8dc5402ffa97f6a7533c5c5d158e1b93c475`
against `9b36cab0f353ed470243b3840a7e240880746dcd`. **Changes requested**
for one generated ceiling obligation. I found no unsafe execution of an
admitted program in the reviewed model. This review covers the source
arguments, execution, duties and abstract tool contract at the stated
commit. Physical delivery and report policy have separate reviews.

## Finding and disposition

`proof/Silver/ScalarWorkerDuties.lean` line 110 checks `48 ≤ 97` for
`.ceiling`. That compares nominal task priority with the protected ceiling.
I decompressed and checked all six retained task Why files across the
`feeder`, `worker` and `unused` cases in
`docs/evidence/scalar-workers-619-20261218/records.json`. Each
`VC_CEILING_PRIORITY_PROTOCOL` label has
`Int.<= System__priority.last System__priority.last`. The declared
priority range is 0 through 97. Thus the generated condition is **97 ≤ 97**.
Both propositions are true, but proving the nominal comparison alone
leaves the correspondence with the original verification condition open.

Use the generated comparison for the duty. Retain the nominal bound and
the acquisition facts separately in its semantic witness at lines 156–160
and `Step.acquired`. The existing distinction in
`StaticTaskToolDomain.lean` line 315 and `StaticTaskToolSafety.lean`
lines 149–153 is a precedent. Check the changed duty and its callers at a
successor commit. I reported the issue to the lead. This review assigns no
verification result to a later repair.

## Checks and scope

The Lean references below abbreviate the common `proof/Silver/ScalarWorker`
prefix.

- **Admission and reachable calls.** `Admission.lean` lines 22–62, 106–140
  and 190–219 agree with `src/silver_output_profile.adb` lines 11807–11967
  on the three protected procedures, entry in slot 2, full Integer domains,
  ordinary fourth helper and direct Boolean barrier, including the formal
  hiding check. I checked the signature, frame and completion readers
  around lines 10401–10590 and 11116–11326 for the mandatory first
  assignment before reading the out value. `src/silver_static_tasks.adb`
  lines 291–444 and `Reader.lean` lines 146–168, 185–244 and 281–294 bind
  the ordered distinct local occurrences in either declaration order.
  `Calls.lean` lines 55–157 derives worker calls [2, 4, 3], feeder [1],
  a sole entry caller and no Main or indirect edges.
- **Original operations and helper.** `Prefix.lean` lines 86–144 and 196–235,
  `Actions.lean` lines 26–170 and `Program.lean` lines 37–143 connect
  initialization, the three actions, their full domains and grouped checks
  to the completion rows. I traced the original dispatch, checked call-free
  actions, silent returns and write frames through
  `ProtectedActionAssociation.FromRow`, `ProtectedActionNonblocking` and
  `ProtectedActionHistory.lean` lines 14–21 and 64–92. The direct
  `ActionSeeds` route preserves the existing package route.
  `FunctionHeader.lean` lines 177–205 excludes the expression arm at the
  original cursor. `Function.lean` lines 21–41 and 83–116 installs the
  ordinary helper after the protected procedures, with empty effects and
  no earlier callable scalar bodies. `FunctionBody.lean` lines 48–58 and
  69–119 derives total deterministic, quiet and frame-independent behavior
  on the full Integer domain and fitting frames.
- **Interleavings.** `Execution.lean` lines 147–255 and `ExecutionSteps.lean`
  lines 42–81, 88–152 and 166–224 model independent activations and Main
  after both, checked dispatch, and private locals written by copy-back
  and assignment before use. A closed entry queues only the computing
  worker. A feeder servicing the queue retains the lock through release.
  The worker may resume, copy and compute before unlock. Publication
  captures its input before acquiring the lock anew. `Queue.lean`
  lines 35–182 proves preservation and the queue bound. `SafetyHistory.lean`
  lines 19–87 and 96–171 and `Safety.lean` lines 28–53 and 78–116 cover
  alternating transfers, chronological checked history, private values,
  store exclusion, logical priorities and an enabled transition after
  each finite prefix. Blocked choices can stutter indefinitely. This
  permits starvation and gives no eventual-publication guarantee.
- **Runtime evidence.** I compared Ada RM 6.4.1, 9.5.1–9.5.3, pinned GNAT
  `s-tpobop.adb` lines 281–346, 367–421 and 501–610, `s-tasque.adb`
  lines 489–521, `s-tasini.adb` lines 812–840 and `s-taenca.adb` lines
  404–423 for the queued record, completion before unlock, early wake
  recheck and handoff. `s-tarest.adb` lines 328–435 and 661–664 support
  the activation analysis, subject to the master wait assumption in
  `docs/scalar-worker-runtime.md` lines 135–141. The retained
  `docs/evidence/worker-computation-422-20261218/linked.txt` shows the
  store at 65a7, temporary load and copy at 68ac and 68ae, Decode and
  Candidate at 68b6 and 68bb, input capture at 68be, Claim at 68cd and
  fresh lock at 6719. This is evidence from the particular retained link.
- **Witness.** `ExampleProgram.lean` lines 15–55 and 178–215 matches the
  sample bodies by inspection. `Example.lean` lines 80–105 and 139–172
  covers both orders and entry paths, including early resume and waiting
  for release. It demonstrates preservation of 101 across an intervening
  102 and publication of 1 while 102 remains pending. This hand-instantiated
  mathematical witness does not itself derive a reading from sample bytes.
- **Discharge.** `Duties.lean` lines 19–101 and 145–244 supplies grouped
  source checks and 21 structural duties, six per worker. Some Boolean
  conditions only test metadata such as empty timing or the three
  protected routines. Semantic support comes separately from `WorkerValid`,
  `Step.safe`, `Step.persistent`, `Prefix.persistent`, `Step.acquired`,
  `History`, `Worker.Fits` and `FunctionSource.Independent`. I observed
  the original SPARK flow witnesses for Command, Request, Candidate and
  Decode. `Pipeline.lean` lines 75–124, 143–206 and 227–279 accounts for
  each source position by generated refinement or external elimination
  and requires a permutation of the structural duties. Parsing, faithful
  generation, bounded solver completion, fixed library verification,
  building and compilation equivalence are explicit external premises.
  `model_contract` demonstrates consistency for a supplied reading. The
  mathematical length-plus-one bound gives no native solver time bound.

## Limits to retain in the trust description

The bidirectional compilation contract in `Pipeline.lean` lines 108–124
and 164–183 concerns the abstract response to each supplied choice.
Synchronization and internal operations are collapsed. Arbitrary mathematical
private values in `initialWith`, even beyond Integer range, model unspecified
contents until the first write. The contract assumes preservation and
realization at that level. It gives no evidence that Linux schedules every
choice sequence or physically initializes every such value. `State.priority`
models the logical ceiling. GNAT enables `PTHREAD_PRIO_PROTECT` conditionally
in `s-taprop__linux.adb` lines 241–247 and 371–378. Avoid attributing an
actual scheduler priority of 97 to an unprivileged process.

## Review record

The assignment selected GPT-6.3 Astra at Max. Runtime model and effort
confirmation, tokens and cost were unavailable to this reviewer. Inspection
used CPU 6 on Linux. I saw no project-specific axiom or unfinished proof in
the reviewed sources. I performed no build, prover run, kernel or axiom audit,
fresh link or runtime observation. Native validation time is inapplicable.
Review began on 2026-12-19 at 00:43:01 UTC and ended at 00:48:09 UTC
(308 seconds elapsed).
