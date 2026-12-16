# Entry completion after an early wake

[Closing review](closing-review.md) · [Finding #584](https://github.com/berkeleynerd/silver/issues/584) ·
[Language](../../../../language.md#protected-entry-barriers) ·
[Runtime assumptions](../../../trusted-boundary.md#static-task-boundary) ·
[Original delivery](../delivery/README.md)

A worker calling a closed entry must stay pending until the action finishes.
The wait primitive permits the thread to wake before completion.
Silver now selects a GNAT path that checks completion again before
returning to the caller. A barrier may remain closed forever.

## Why the selection changed

The [additional reviews](reviews.md) covered `8ef607ef83`. In both
[original Linux products](original-runtime.json), GNAT 16.1 selected
`System.Tasking.Protected_Objects.Single_Entry`. The task lock protected
the initial `Done` test against a lost notification. But `s-tposen.adb`
lines 148–154 and 354–360 performed only one sleep. The primitive's
contract in `s-taprop.ads` lines 369–376 expressly permits a spurious
wake. The Linux implementation in `s-taprop.adb` lines 584–603 makes
one condition wait. An early return would let the worker start another
call with its first record still queued. On a closed barrier, that can
reach `Program_Error` at `s-tposen.adb` lines 280–286.

This breaks the justification for applying the [queued-step rule](../../../../proof/Silver/StaticTaskQueue.lean)
to a compiled execution. It is a gap in the runtime argument. No one
observed a spontaneous early return in a Silver application.

## Configuration and caller bound

[Compiler change](https://github.com/berkeleynerd/silver/commit/d9a37489c5eb2cb34a57b4a814607324b8d492df) ·
[Exact configuration](../../../protected-objects-report-capacity.md#producer-and-audit) ·
[Independent profile review](profile-review.md)

For all protected forms the driver writes the same 426-byte
`ravenscar.adc` for proof and build. The review used identical bytes
in its experimental `revised.adc`. The compiler keeps the original
application units. It compares the configuration at the tool boundaries.
The same project path must remain stable. The
[rendering and byte comparison](../../../../proof/Silver/ProtectedToolProject.lean)
and [driver correspondence](../../../../proof/Silver/ProtectedToolDriver.lean)
cover the revised text.

Ada 2022 [D.13](../../../../references/ada/2022/RM-D-13.html) defines the
requirements of both profiles. Jorvik already supplies ceiling locking,
FIFO within priorities, blocking detection and the shared restrictions.
The file adds the two maxima of one, simple barriers, bans on implicit
heap allocation and relative delay, and the exclusions of `Ada.Calendar`
and `Ada.Synchronous_Barriers`. A direct private Boolean is also a pure
barrier. Sequential partition elaboration remains explicit. The Silver
fragment, including the one-caller rule, is unchanged.

Two different choices matter on GNAT 16.1.

* The partition limit `Max_Entry_Queue_Length => 1` retains SPARK's
  distinct-caller check. The per-entry operand remains zero. The
  [two-caller experiment](controls.json) still fails for the intended
  maximum. Silver independently derives the one caller from the program
  and checks the two phases of the ALI graph. A zero operand supplies
  no evidence of queue capacity.
* GNAT's named Ravenscar profile additionally selected its internal
  `No_Entry_Queue` shortcut. The complete revised configuration omits
  that shortcut. With this entry declaration the compiler selects
  `Protected_Entry_Call` and the general waiting loop. The queue bound
  alone does not determine this selection.

## Linked path and controls

[Production receipts](controls.json) · [Runtime review](runtime-review.md) ·
[Independent implementation and product review](implementation-review.md)

On Linux x86-64 the compiler built at [`9ac6baf936`](https://github.com/berkeleynerd/silver/commit/9ac6baf9364520395f3c7a0646afce8d0b0c6ac2)
checked and compiled these [original inputs](../records.json) in managed
run `20261216T200657-829d82209fef`. Each case used the general entry
path. The addresses are hexadecimal offsets in the linked production
images. Counts are application checks.

| Case | Checks | Consumer call | Sleep | Retry branch → target |
| --- | ---: | --- | --- | --- |
| `event` | 70 | 6625 | e5f0 | e607 → e5e8 |
| `initially-open` | 70 | 6625 | e5f0 | e607 → e5e8 |
| `never-opens` | 70 | 6625 | e5f0 | e607 → e5e8 |
| `mailbox2` | 71 | 66a5 | e670 | e687 → e668 |

The checks covered source and runtime snapshots, configuration bytes,
proof reports, ALI phase agreement, compiled restrictions, binder
policies, object imports and linked instructions. The production programs
stayed alive and silent with two workers until external stop. Bounded
observation cannot establish a transfer, fairness or a deadline.

The pending worker releases the object. It can return immediately if its
atomic state already shows completion. Otherwise `Wait_For_Completion`
holds the task lock around the test and rechecks after each sleep.
Opening the barrier with a call queued removes the call and runs its body
on the updated state under the same object lock. The service routine
publishes completion under the caller's task lock and can signal the
caller **before** object unlock. An immediately resumed caller has to take
the object lock before preparing its next record. No new acquisition
intervenes within that protected action. The admitted form excludes
cancellation, abort, nested calls and requeue.

### Controlled early returns

Run `20261216T200955-90dcd6c4ff7d` linked a separate test executable from
the closed case's three objects and the same GNAT archives. A test-only
linker wrapper around `pthread_cond_wait` forwarded the environment
thread unchanged. For the worker it made four timed waits with an expired
absolute timeout, required `ETIMEDOUT` on each, then returned success to
GNAT. On invocation five it logged the call before forwarding to the real
wait. All five records had the same worker, condition variable and return
address (`0x40d075` just after Sleep in the test link). The process was
alive with three threads, no standard output and only those five records
on standard error before external stop. Rehashing the unmodified
production files before and after confirmed their identity.

This exercises repeated retries after simulated successful returns.
The fifth marker does not establish a kernel sleep. The instrumentation
is absent from production and never injected a return into the separate
environment wait.

### Storage and environment

On this GNAT x86-64 layout the general protection record includes one
inline two-link queue at offsets 192–207. The task reuses its first call
record with no argument payload. A fixed communication block and a single
outstanding call suffice across arbitrarily many iterations. The
[original declaration bound](../README.md#storage-and-execution) allows
at most 315 private fields in 4,096 bytes. Allowing eight bytes including
alignment per scalar gives `208 + 8 × 315 = 2,728` bytes for the object.
The four controls each measured 216 bytes for `gate`, 16 for `gateTA`,
24 for the separate finalization node `gateMN` and 3,504 per worker.
Stacks, successful allocation and functioning runtime services remain
environmental requirements.

Activation waits on a count. Only the final acknowledgement can signal
the environment condition. The subsequent restricted master wait after
Main still uses a single sleep. The [runtime analysis](runtime-review.md)
depends on the recorded glibc 2.41 implementation, fresh condition state,
working mutex and futex operations, and no unrelated notifications,
interposition or cancellation. The activation signal leaves no credit
for the master wait. The review's long-sequence analysis concerns the
earlier worker path. The current worker checks the completion predicate
regardless of why it woke. Requalify changes to these dependencies.

These observations support the [external runtime premise](../../../trusted-boundary.md#static-task-boundary)
on this Linux installation. Source and proof producer fidelity, bounded
tool completion, compilation correspondence and the separate
[#542](https://github.com/berkeleynerd/silver/issues/542) qualifications
still apply. This record makes no macOS claim.

## Compiler validation

[Focused native checks](focused-verified.json) cover the complete
[changed units](focused-entities.json) at `d9a37489c5`. All eight catalogue
entities and 16 driver entities were in full SPARK mode. The catalogue
passed six flow and 27 proof checks. The driver passed 46 flow and 233
proof checks. The final-policy reports, SARIF and source hashes agreed.

The [initial focused](initial-lean-focused-verified.json) and
[initial complete](initial-lean-complete-verified.json) Lean checks at
`9ac6baf936` passed. The implementation review prompted a
[comment correction](https://github.com/berkeleynerd/silver/commit/71762c795d11298d6a3c179724ee77e986077aa6)
in the rendering module. The [final focused check](lean-focused-verified.json)
covered 2,715 modules and 267,258 declarations. The
[complete incremental Lean 4.34.1 check](lean-complete-verified.json)
covered 3,028 modules and 291,943 declarations. Its fresh audit found
only `propext`, `Classical.choice` and `Quot.sound`. Verification covered
3,144 shared inputs, 3,030 workspace inputs and 18,160 artifacts.
This used two workers on CPUs 4–5, two threads and 24,576 MiB per
process, with ordinary imported artifacts.

### Complete native proof and the warm cache

The [complete GNATprove run](native-full-inventory.json) at
`d9a37489c5` succeeded on Linux x86-64. Managed run
`20261216T202341-4e4ee65c8fe6` took 902.7 seconds with six workers
on CPUs 0–5. It used CVC5, Z3 and Alt-Ergo at 60 seconds and 4,000 MiB
per solver. This forced full unit analysis with existing sessions and
a warm cache. The figure does not estimate a cold run.

The managed audit, 85 unit reports, text summary, SARIF and matching
provenance cover 1,563 entities, 2,447 flow checks and 21,416 proof
checks. The inventory includes 18 imported and 62 vendor specification
entities. All 67,764 solver groups have a valid result. The 19 individual
limit records can include cached attempts. None left an open obligation.
The [two focused runs](focused-verified.json) agree with the full sites,
rules and owners. Their 312 checks are included in the full total.

The [reconciliation](session-summary.json) compares the earlier full run
`20261216T033516-864e3dfe0e15` with this one. All 12 tool hashes and
2,732 of 2,734 input hashes agree. The only differences are the driver
and catalogue bodies. For the 84 units other than the driver, all 2,401
flow and 21,183 proof rows agree as multisets after resolving entity IDs
and dropping message numbers. That comparison includes proof trees.
For the driver the 46 flow and 233 proof sites agree by owner name after
accounting for the seven added lines. That historical site comparison
excludes solver trees and statistics. The current full audit checked
the actual solver groups.

An initial follow-up script assumed an unchanged Why3 session could not
have a new work order. It stopped at `silver_catalogue__bytes`. The
compiler proof and report audit had already succeeded. We retained both
results and checked the work orders and session files separately.

* All 1,191 work orders were written during this run. Of the 357 session
  and shape pairs, 345 kept the prior bytes and timestamps, eight were
  rewritten with matching prior backups, and four were new.
* The 36,501, 876 and 317 goal nodes in those respective groups all have
  the proved flag. The counts include intermediate nodes. The other 834
  work orders have no corresponding session directory.
* The [inventory](session-comparison.json) records file hashes and
  classifications. These counts cannot establish which cache entries
  were consumed. The current discharge evidence comes from the audited
  reports and inputs.

The [independent cache review](cache-review.md) reconstructed 1,191
distinct keys from the actual work orders and matched the corresponding
replies to all 21,416 proof rows by check kind and proof tree. For the two
changed units it also matched all 260 proof rows by qualified owner. The
lead reran the [read-only comparison](cache-review-keys.py) on the same
retained installation and obtained byte-identical [results](cache-review-keys.json).
The comparison needs the original native work directory and policy cache.
It does not run any solver.

## Regression and input applicability

The [test inventory and receipts](regression-final.json) cover **1,104
distinct top-level methods** on Linux. The complete run
`20261216T201039-b993f6c829e2` at `9ac6baf936` passed all 1,104 in
10,092.722 seconds. After checking the complete log, the input manifest
and both executable hashes, the same checkout advanced to
[`97ac907392`](https://github.com/berkeleynerd/silver/commit/97ac907392b928267df9165b32e94cf11d43fe54).
Both runs used CPUs 6–7, a 65,536 KiB stack limit and private temporary
storage. The compiler and Image adapter retained identical hashes.

The changes after the full test pin were a three-line Lean doc comment
and two Rosetta wording edits. Run `20261216T230000-8ca0fb5315c2` passed all 45
methods in the following modules in 480.663 seconds. These results
replace their earlier counterparts. The other 1,059 methods keep their
full-run results. Neither run had a missing method, skip or failure.

| Scope | Methods | Reason for the rerun |
| --- | ---: | --- |
| `test_lean_source` | 17 | Source-policy tests scan the actual Lean files, including comments. |
| `test_platforms` | 16 | The fixture copies the proof tree and checks setup and routing, including through a symlink. |
| `test_rosetta` | 12 | The tests import the renderer and exercise the CLI, cache fixtures and deterministic rendering. |

The [input comparison](input-comparison.json) checks all 3,414 managed
test inputs on each revision. Only `ProtectedToolProject.lean` and
`rosetta/refresh.py` changed in that inventory. The latter edit affects
the admission question for an already supported construct. The separate
`assess.js` change edits only the assessor's prompt. The tests do not run
that workflow. Node parsed the exported metadata and the workflow body
inside an async function before and after. The template's top-level
return requires the workflow context.

The [supplemental check](fixtures.json) verified 626 additional files,
including the tutorial and indexed reports, against both Git snapshots
and current bytes. It checked the decompressed hashes of 435 blobs and
the 22 language heading targets referenced by 103 samples. None of the
later documentation edits touches a consumed fixture.

### Matching checkouts

The native build and full proof at `d9a37489c5` used the same 2,734
inputs. The test-only commit at `9ac6baf936` changed five Python test
files. Across the two compiler installations all 12 tool hashes and
2,731 build inputs agree. The two generated specifications differ only
in checkout paths. The Alire settings differ in paths and the index
update time. The 159 inputs shared between native and Lean agree.

The two complete Lean audits differ only in the commented file, both
in the shared inputs and in the generated workspace. All 3,144 final
shared inputs match the affected test inventory. The other 46
workspace files, including generated certificates and source lines,
match the test and checked-in bytes. The comparison verified 3,406 tracked files against the
applicable receipts. The [independent closing review](closing-review.md)
covered [`48cf406cc9`](https://github.com/berkeleynerd/silver/tree/48cf406cc95a682da96736171ec77c7608c27d23), including the input
comparison and the 1,059 retained and 45 fresh method results. The
closing record changes only documentation and evidence.
