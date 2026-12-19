# Scalar worker transfer on Linux x86-64

[Issue #616](https://github.com/berkeleynerd/silver/issues/616) ·
[Delivery plan](scalar-workers.md) ·
[Runtime inventory](evidence/scalar-worker-runtime-616-20261218/records.json) ·
[Original inputs and reports](evidence/scalar-workers-619-20261218/README.md)

Both task orders use GNAT's general entry implementation. The caller
passes a pointer to a temporary on its own stack. A feeder servicing
a queued entry writes through that pointer and can wake the worker
while still holding the object lock. The worker copies the completed
value and computes privately. Only its next protected procedure can
apply the result to the shared state, which may already have changed.

## Evidence and applicability

The inventory identifies two **direct managed tool probes** on
2026-12-18, with the first task named by each order key. The
[original experiment](evidence/worker-computation-422-20261218/README.md)
places Feeder first. The other exchanges the task declarations and
the corresponding bodies. Both use the original 428-byte specification,
1,280-byte body and 94-byte Main, totaling 1,802 bytes. For each order
the eleven input digests agree with both managed runs and the linked
report index. The reviewed builds use the six support files from
[src](../src/), the [probe project](evidence/worker-computation-422-20261218/probe.gpr)
and the [driver's](../src/silver.adb) exact 426 configuration bytes.

All four runs matched the [tool and argument inventory](evidence/worker-computation-422-20261218/receipt.json)
after normalizing the executable and project paths. This includes the
other 13 managed inputs by basename and digest. GNAT and GNATprove
16.1.0 and GPRbuild reporting 26.0.0 used indexed sources, Ada 2022,
assertions, overflow checks and one job. Analysis uses the Image adapter,
all units, checks as errors, level 2, CVC5/Z3/Alt-Ergo, 100,000 steps,
zero timeout, memory limit 1,000, no loop unrolling or inlining.
The native build adds `-gnatdM`. The link names the two application
objects, binder object and pinned GNAT and GNARL archives. The archives,
host glibc 2.41, `s-oscons.ads` and `ada__model.mlw` matched the
[mailbox inventory](evidence/integrated-mailbox-602-20261218/runtime.json).
Its 23 runtime sources agreed with the native and prover installations.

Each order gave 23 flow and 52 proof checks including nine package
checks. These checks leave the generated descriptor, pointer checks,
linkage and runtime behavior to the compiler and runtime qualification.
For integrated verification compare the actual inputs, project,
configuration, reports, ALIs, binder and selected runtime again.
For each unstripped Linux executable the [comparison script](evidence/scalar-worker-runtime-616-20261218/compare.py)
reads the ELF without launching it. Run from the checkout root.

```sh
python3 -B docs/evidence/scalar-worker-runtime-616-20261218/compare.py feeder FEEDER_FIRST_BINARY
python3 -B docs/evidence/scalar-worker-runtime-616-20261218/compare.py worker WORKER_FIRST_BINARY
```

It requires a reviewed whole-image digest and compares the full
`.text`, selected code spans, symbol layout, callback relocations and
named dynamic dependencies. Both probes and both reviewed Silver images
matched. All four failed with the opposite order. A different image
requires checking applicability again. Loaded libraries and the
environment still need separate checks. This review covers Linux only.

### Silver product comparison

The two original Silver products retained on 2026-12-19 used a shorter
workspace-relative RPATH than the direct tool probes. In each order
the Main, package and binder objects and binder specification matched
their probe byte for byte. The generated binder bodies differed only
in path comments. The raw worker, feeder, action and dispatch code
spans and callback relocations agreed. The full text digests differed,
prompting a separate comparison of every changed instruction.

| First task | SHA-256 of the reviewed Silver executable | SHA-256 of its raw text section |
| --- | --- | --- |
| Feeder | `fa27ec9063f72f54968e1e146efe7a3964d13c39b0d571a13268c7a22ff05338` | `eb76cc4256374b073108d478401e94ff8448be27a18414aaa805951480cbbc75` |
| Worker | `c7bec39f1e0294599ce8005cc408313509162fae0f59db79d0b189655458c5b0` | `41d217817a375c2cb55d2224aa60bca630bfcc9812447f5c1f5b44dfd4f48050` |

The shorter RPATH reduced `.dynstr` from 0x830 to 0x80b bytes.
The procedure linkage table moved from 4550 to 4530 and `.plt.got`
from 4e10 to 4df0. The aligned text section still starts at 4e40.
For both orders I compared the target labels in `objdump -d` for all
55,832 text instructions. All 537 changed calls and 69 changed jumps
kept the same PLT symbol, now 32 bytes earlier. For these exact products
the comparison script checks each direct opcode, destination and
displacement, restores the 32 bytes of displacement in a private copy
and requires the original full text hash. No other text bytes changed.

The PLT stubs have the same operations, associated GOT slots and
relative jump to the shifted resolver. The initialization section
moved 40 bytes and retained its GOT reference and local branch.
Both relocation sections, dynamic symbol listings, read-only data,
writable data and exception tables agreed. The frame listings differ
only in the two PLT ranges. Both select `/lib64/ld-linux-x86-64.so.2`
(SHA-256 `e897c388c48def252a2d445cbc10e16631d2653d08d5e733189c7399ddf881a2`).
Neither RPATH directory in any product supplied a shadow libc or loader.
The same loading and synchronization assumptions apply to all four.

## Elaboration and activation

For both Main and the package the phase-one and final proof ALIs
agreed byte for byte. Application dependency rows including timestamps
and checksums agree between analysis and compilation. Each names the
same configuration. The policy rows are `P DB LC TF GP ES` in proof
and `P DB LC TF ES ZX` in native ALIs. Recorded usage can differ.
All have the same 27 restriction rows in the inventory. The
[profile qualification](evidence/protected-entries-570-20261216/repair584/profile-review.md)
applies to Jorvik with both one-entry maxima, simple barriers, no
implicit heap allocation, no relative delay, both excluded units
and Sequential elaboration. The native package records `T 2 2`.
Both binders import general protected entries, operations, entry calls
and restricted stages. Neither imports Single_Entry. Locking, dispatch
and elaboration are C, F and S, blocking detection is on, and main
priority and default stack request are −1. The
[default priority argument](evidence/integrated-mailbox-602-20261218/runtime.md#configuration-activation-and-priorities)
gives 48 for both workers and ceiling 97 for the singleton.

Offsets below are hexadecimal virtual addresses from `objdump -d`
before relocation. In both images adainit elaborates the specification
and body at 5e67 and 5e6c. Gate initialization at 6948 precedes the two
task initializations at 6996 and 69c4. The initializers load the
corresponding task bodies at 6268 and 632a, then call restricted
creation at 628d and 634f. Sequential activation at 5e82 follows
elaboration. A task may enter its loop after its own acknowledgement
while its peer is still activating. The activation wait at 9218 checks
the count again at 9225. Main at 5ee4 follows both acknowledgements.

| Worker instructions | Feeder first | Worker first |
| --- | --- | --- |
| Feeder acknowledgement and Offer | 67d8, 67e7 | 68c0, 68cf |
| Worker acknowledgement and temporary address | 684e, 6853 | 67d8, 67dd |
| Entry call | 6886 | 6810 |
| Pointer test and failure call | 688f, 68a3 | 6819, 682d |
| Temporary load and Request assignment | 68ac, 68ae | 6836, 6838 |
| Decode and Candidate assignment | 68b6, 68bb | 6840, 6845 |
| Value capture, Claim and loop back | 68be, 68cd, 68d2 | 6848, 6857, 685c |

The environment's master sleep after Main at 9286 has no retry.
A return can raise at 929f. The [glibc argument for this separate wait](evidence/protected-entries-570-20261216/repair584/runtime-review.md#storage-and-environment)
requires a fresh environment condition. Only the last activation
acknowledgement may signal it. Entry completion targets the worker's
condition. Correct mutex, condition and futex service, no cancellation,
unrelated notification or interposition, and the qualified library
behavior remain premises.

## Caller storage through both service paths

1. **Prepare while live.** The unbounded worker loop retains one
   frame. Relative to its frame pointer, the four-byte Integer temporary
   at −0x24, eight-byte descriptor at −0x30, communication block at
   −0x40, Request at −0x14 and Candidate at −0x18 are disjoint.
   Each iteration puts the temporary's address in the descriptor.
   The initializer at d120 uses communication fields at 0, 8 and 9.
   The caller passes Gate+16, index one, the descriptor address in
   RDX, mode zero (Simple_Call) and the communication block in R8.
   Neither private variable supplies a value to the entry.
2. **Register under the object lock.** In
   [Protected_Entry_Call](../references/gnat/16.1/gcc/ada/libgnarl/s-tpobop.adb#L501)
   at d890, d8a8 saves RDX. Locking at d8de precedes incrementing the
   nonnested call level from zero to one and selecting its 96-byte
   [record](../references/gnat/16.1/gcc/ada/libgnarl/s-taskin.ads#L837)
   at d8f2–d912. The reload at d96c and store at d971 install the
   descriptor address at record+0x10. The state at record+9 is atomic.
   The initialization at 60f5, 611c and 613b supplies the table and
   index function 676a. ELF relative relocations at 515f0 and 515f8
   select the barrier 63ba and action 64e8.
3. **Open or enqueue.** The call at d9ae tests the barrier via d61d.
   When open, d783 loads record+0x10 into RSI for the action at d7a7.
   When closed the queue was empty. The path through d65d and d6af
   enqueues the one caller. The service pass at d9c3 still sees the
   closed barrier since nobody else can write under this lock. Release
   through d311 permits the feeder to enter. The worker cannot advance
   to another iteration while its call remains pending.
4. **Service from Offer.** The feeder locks at 649c, executes Offer
   at 64a8 and services through 64ba, 646b and db60 under that same
   acquisition. The [selection](../references/gnat/16.1/gcc/ada/libgnarl/s-tasque.adb#L489)
   at d1f9 calls c380. A still-closed call remains queued. An open
   call is removed and d251 loads the same record+0x10 into RSI for
   d270. At most one call can be selected. No requeue, timeout, abort,
   second caller or nested entry can intervene.
5. **Write then complete.** At 64f5 the action saves RSI. Its checks
   at 6504, 6526 and 657e test a non-null descriptor and temporary
   address. Both are live stack addresses. No intervening step changes
   the descriptor. In this example 6599–65a7 writes Code through the
   pointer, 65ad clears Pending and 65bb calls Complete_Entry_Body,
   which clears the exception field at d159. This action has finished
   using the pointer before the runtime publishes completion. Other
   admitted actions require assignment on every path and safety over
   the full declared domains.
6. **Publish and wait.** The immediate path through d7bb and d71f–d732
   and the queued path at d287–d29f use the caller's task lock.
   [Wakeup_Entry_Caller](../references/gnat/16.1/gcc/ada/libgnarl/s-tasini.adb#L812)
   exchanges the state to Done (4) at b348 and can wake a sleeping
   caller at b385. The queued caller can resume **before** the feeder
   releases Gate at d311. The caller's own service pass has already
   released Gate before its state test at d9c8. If completion is seen,
   da4b–da5b still takes and releases the task lock. Otherwise da83–da93
   takes that lock around [Wait_For_Completion](../references/gnat/16.1/gcc/ada/libgnarl/s-taenca.adb#L404).
   A completion before this acquisition is observed before sleep.
   Every return from e8b0 passes the same test at e8c0–e8c7 and waits
   again while pending. An early wake alone cannot enable copy-back.
   A delayed wake leaves the result live. Only the fast path at da53
   or the wait exit at e8df [decrements the level](../references/gnat/16.1/gcc/ada/libgnarl/s-tasuti.adb#L200).
7. **Copy back and reacquire.** The task-lock handoff and atomic state
   give visibility of the completed write under the runtime assumptions.
   After exception checking at d9fc the caller tests the unchanged
   pointer and copies the full Integer into Request. No service retains
   a live use of that pointer. A residual address in the record is
   overwritten under a new acquisition before the next submission.
   Decode at 677a runs outside the worker's protected actions. Its
   result is saved to Candidate and captured by value before Claim
   locks at 6719. The wrapper saves the input at 66fb, passes it to
   the action at 672a and services via 673c and 66e5 before returning.
   This caller has no pending entry then. Only now can the worker
   reuse the temporary.

An offer can intervene before the new acquisition. In the
[example](../proof/Silver/ScalarWorkerExample.lean), Take delivers 101,
another Offer makes 102 pending and Claim applies the decoded 1 without
overwriting 102. This property depends on those bodies. In general
the publication action uses its own captured result and the state it
finds on acquisition. The [original observation](evidence/worker-computation-422-20261218/README.md)
saw three silent threads in 20 samples before external termination.
It did not observe a transfer or distinguish service from starvation.
The reviewed code permits indefinite waiting. There is no fairness,
throughput, real-time dispatch or eventual publication claim.

## Execution storage and work

The application has two static workers, one singleton, one entry,
one outstanding simple call, no recursion or author allocation and
no growing history. Each completed worker iteration executes one
entry action, one call-free ordinary function and one publication.
One feeder iteration executes one procedure and may service the
worker's single entry. Even if the action leaves the barrier open
there is no second waiting caller. The 63 charged operators bound
written sites across the three files. Repeated visits, contention
and wake retries have no finite total bound.

Let D count private cells and L initialized scalar locals across all
actions and the function. With the 4,096 original bytes and at least
the 13 bytes of `A:Integer:=0;` per such declaration, D + L ≤ 315.
The two uninitialized task variables are separate. On this ABI allow
eight bytes per scalar including padding for the 32-bit Integer and
smaller Boolean. D and L together allow 2,520 bytes of value storage.
The two task locals, one output temporary, one function input and
result and one publication input add six Integer values. The example
also uses the eight-byte descriptor and a 16-byte communication area.
These value counts exclude compiler copies and expression temporaries.

| Resource | Linux selection |
| --- | --- |
| Singleton | The [entry layout](evidence/protected-entries-570-20261216/repair584/README.md#storage-and-environment) includes one queue at bytes 192–207 of the protection record. Allow 208 + 8D ≤ 2,728 bytes. Both images have a 224-byte Gate, 16-byte callback table and separate 24-byte finalization node. |
| Task objects | Each is 3,504 bytes including the task control block and reused call record. Together they occupy 7,008 bytes. |
| Primary stack requests | The [stack calculation](evidence/static-tasks-547-20261215/capacity.md#binder-and-worker-resources) applies. The unspecified requests at 624a and 630c select 2,097,152 bytes via bc1e and 1ff83. Creation adds 32,768 at 85e0–85ec, giving 2,129,920 per worker and **4,259,840 bytes** together. |
| Initial secondary stacks | Three 10,240-byte payloads including the environment. The binder pool occupies 30,960 bytes. Growth remains possible. |

Selected frame contributions from the linked prologues include the
return address, saved registers and explicit stack adjustment.
The restricted task wrapper at 92b0 contributes 1,344 bytes, the
worker 96, the feeder 64, each protected procedure wrapper 64 and
its unlock helper 32. Service_Entries tail-jumps at db75 to the
80-byte service frame. Protected_Entry_Call contributes 96,
PO_Do_Or_Queue 48, Take 144 and Wait_For_Completion 48. Decode uses
36 bytes including 20 below the stack pointer in the leaf red zone.

The selected immediate action frames total
`1344 + 96 + 96 + 48 + 144 = 1728` bytes. Queued service on the
feeder gives `1344 + 64 + 64 + 32 + 80 + 144 = 1728` bytes.
Both stacks must accommodate the entry. These probe subtotals exclude
surrounding and deeper calls, runtime and OS frames, guards, TLS,
signals and environment stack. Other bodies can change frame sizes.
Successful thread creation, adequate stacks and storage throughout,
and working synchronization remain environmental requirements.
