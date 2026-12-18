# Periodic mailbox runtime on Linux x86-64

[Issue #602](https://github.com/berkeleynerd/silver/issues/602) ·
[Original probes](README.md) · [Runtime and product inventory](runtime.json) ·
[Capacity](capacity.md) · [Trusted boundary](../../trusted-boundary.md#periodic-mailbox)

Both worker orders selected the general GNAT protected-entry path and
the monotonic absolute delay. This qualification combines the
[entry completion review](../protected-entries-570-20261216/repair584/runtime-review.md)
and the [clock review](../periodic-workers-586-20261217/timing-review.md)
on the same target. Their separate early-wake and simulated-clock
experiments remain evidence about the earlier executables.

## Inputs and applicability

The [records](records.json) identify 48 distinct compressed fixtures by
the SHA-256 of their contents. All 48 decompressed files agreed with
the original probe workspaces or launcher logs. For each order, the
eleven input hashes agreed with both managed jobs' prepared inventories.
The six SPARK reports, SARIF and summary also matched the proof runner's
separate archive. The producer-first source matches the three
[sample files](../../../samples/periodic_mailbox/) at `7da4ab194d`.
The other order exchanges only the two declarations and the corresponding
task bodies. Each support file matches its original in [src](../../../src/).

The four jobs agree on the recorded tools, including GNAT and GNATprove
16.1.0 and GPRbuild reporting 26.0.0. The link commands name the pinned
`libgnarl.a` and `libgnat.a`. Those archives, host glibc 2.41,
`s-oscons.ads` and `ada__model.mlw` matched the
[#420 digests](../periodic-workers-586-20261217/README.md#runtime-qualification).
The 23 [listed runtime sources](runtime.json) matched the installed
native and prover copies, including the Linux variants. GNAT, GNARL,
the time model and OS services remain external dependencies.

These were direct managed tool probes. The probe project has its own
paths, verbose logging and separate proof and build subdirectories.
It uses the [driver's](../../../src/silver.adb) production application
settings, including indexed naming, the Image adapter, all units,
checks as errors, level 2, CVC5/Z3/Alt-Ergo, 100,000 steps,
`--timeout=0 --memlimit=1000`, no loop unrolling or inlining, and one
worker. Both tools used Ada 2022, assertions and overflow checks. The
native build alone added `-gnatdM`. The binder consumed the compiled ALIs.
The [run inventory](runtime.json) separates the native tool phase from
the total managed time. It identifies the inspected binder, object and
executable files by hash. These files stayed in the probe workspaces.

For an integrated Silver run, check the actual input snapshots,
configuration, generated project, reports and compiled selection for
each order. The addresses below belong to the two probes. A different
binary needs its own check of the relevant paths. Changes in compiler
settings, clock representation, runtime or libc require reassessment.
These probes establish no integrated compiler audit or macOS result.

## Configuration, activation and priorities

Each project names the same 426-byte `ravenscar.adc` through
`Builder.Global_Configuration_Pragmas`. Its bytes match the driver and
the [reviewed configuration](../../protected-objects-report-capacity.md#producer-and-audit).
The proof logs show it in global generation and analysis. Both native
compilations name it too.

* `Profile (Jorvik)` supplies ceiling locking, FIFO within priorities,
  blocking detection and the shared restrictions. The seven additions
  set `Max_Entry_Queue_Length` and `Max_Protected_Entries` to one, require
  `Simple_Barriers`, prohibit implicit heap allocations and relative
  delays, and exclude dependence on `Ada.Calendar` and
  `Ada.Synchronous_Barriers`. A private Boolean also satisfies the pure
  barrier rule. The [profile review](../protected-entries-570-20261216/repair584/profile-review.md)
  checks Ada 2022 D.13 and GNAT's selection. This retains the Ravenscar
  requirements without selecting GNAT's internal `No_Entry_Queue` shortcut.
* The native ALIs record `P DB LC TF ES ZX` and both maxima. Main records
  the excluded units. Both binders set locking, dispatch and partition
  elaboration to `C`, `F` and `S`, with `Detect_Blocking = 1`.
  They elaborate `Ada.Real_Time` and the application package before
  `Activate_All_Tasks_Sequential`. The private cells are initialized
  before either worker can access them. A worker can start its loop while
  its peer is still activating. In particular, the consumer may queue
  before the producer samples the clock. Main follows both acknowledgements.
* With `Main_Priority = -1`, the [environment](../../../references/gnat/16.1/gcc/ada/libgnarl/s-taskin.adb)
  takes [default priority 48](../../../references/gnat/16.1/gcc/ada/libgnat/system-linux-x86.ads).
  Both [restricted tasks](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tarest.adb)
  inherit it. The [entry object](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tpoben.adb)
  defaults to `System.Priority'Last`, 97. In all four worker Why orders,
  the ceiling test compares the conservative `System.Priority'Last`
  with the same ceiling, **97 ≤ 97**. Neither worker can call from
  another protected action. This reasoning requires mutual exclusion
  and visibility of updates. It provides no privileged OS dispatch.

## Linked paths

Offsets are hexadecimal, from `objdump -d` on the two indexed builds.
The worker bodies move with declaration order. The protected actions
and the runtime instructions cited below agree across both builds.

| Calls and branches in the original loops | Producer first | Consumer first |
| --- | --- | --- |
| Milliseconds, Clock, producer acknowledgement | 661f, 6628, 6631 | 66b7, 66c0, 66c9 |
| Two subtractions and exhausted branch to guard | 6653, 6665, 666e → 6636 | 66eb, 66fd, 6706 → 66ce |
| Addition, absolute delay, Signal, back edge | 667e, 668e, 669d, 66a2 | 6716, 6726, 6735, 673a |
| Consumer acknowledgement, simple entry call, back edge | 6704, 6735, 673a | 661a, 664b, 6650 |

### Producer wait

The producer samples once during activation. It waits outside the
object and can still contend for it after expiration. For the
[guard and period](capacity.md#deadline-count), let `n` be the origin
or prior deadline, `p` the period and `t = n + p ≤ H` the new target.
A late return, intervening consumer actions and queued service can all
delay the next internal clock sample `c`. Monotonicity and successful
prior expiration give `n ≤ c` even after such delays.

Clock reads `CLOCK_MONOTONIC` (ID 1) at 6ac0 and 8304–830c. The
[delay wrapper](../../../references/gnat/16.1/gcc/ada/libgnarl/a-retide.adb)
passes absolute mode 2 at 6d8b–6d93 and 82f0. The
[runtime](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tpopmo.adb)
reads clock 1 at 7687–7695 and takes the signed minimum of `t` and
the low 64 bits of `c + M` at 76ac and 76d8–76e7. M is the 183-day
reserve.
For a future target, `c < t ≤ H` and `t ≤ c + p ≤ c + M`, so the
sum fits and the target survives unchanged. If `c > H`, every target
is due. The internal unchecked sum wraps negative and the signed
comparison at 77dd–77e0 still bypasses the wait. The application
operators themselves check overflow at 68e6 and 6946.

The condition setup requests clock 1 at e1f0. For a future deadline
the code at 7810–7845 converts once and retries zero or interrupted
returns against the same absolute request until timeout 110 under the
[service assumptions](../../trusted-boundary.md#clock-and-absolute-waits).
Both paths unlock and yield. These assumptions include successful clock
selection, normalized nonnegative nondecreasing representable readings,
correct expiration and no abort. Signed proof inputs need not all be
physical Linux readings.

### Consumer and queued service

The consumer uses `Protected_Entry_Call` with index one, no data and
mode zero. It locks before preparing its record (dcde–dd52).
[GNAT](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tpobop.adb)
tests the barrier under exclusion, executes an open action immediately
or enqueues the closed call and releases the object. After release,
ddc8–ddce tests atomic completion. Otherwise de83–de93 takes the
caller's task lock around [Wait_For_Completion](../../../references/gnat/16.1/gcc/ada/libgnarl/s-taenca.adb).
After Sleep at ecb0 it rechecks the state, branching at ecc7 to eca8
while pending. An early wake cannot authorize another submission.

Signal locks, executes and invokes service at 6472, 647e and 6490 via
6441. If the updated barrier opens, service selects the queued call
at d5f9, runs its action at d670 and publishes completion under the
consumer lock at d687–d69f. [Wakeup](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tasini.adb)
can precede the final object unlock at d711. Record reuse requires
another acquisition. The timed caller cannot advance its loop during
this service. The entry visit belongs to the consumer even when the
producer executes it. A scheduling pause can indefinitely postpone
any of these steps. [Schedule and queue consequences](../../../proof/Silver/PeriodicMailbox.lean)

### Environment and observations

The activation sleep at 9618 retests the outstanding count at 961d–9625.
The master sleep after Main at 9686 has no retry and a return can raise
`Program_Error`. It relies on the [separate glibc qualification](../protected-entries-570-20261216/repair584/runtime-review.md#storage-and-environment).
Only the last acknowledgement can signal the fresh environment condition.
Neither a producer timeout nor a call completed for the consumer signals
that condition. Working mutex and futex services, no cancellation,
unrelated notification or interposition, and the qualified library
behavior are required. A failed service can stall execution, cause an
early return, give an invalid reading or lose a worker or the partition
without reliable application notification.

All 20 samples per process showed three threads on guest CPU 0 with
Linux policy 0 (`SCHED_OTHER`) and real-time priority zero. Both
processes remained silent until external SIGTERM after one second.
The observer did not inspect the cells. In the sample a Signal while
`Pending` is already true leaves the same value pending. A Take consumes
that state and clears the flag. Silence and thread counts cannot
distinguish coalescing, prompt service, starvation or a permanent wait.
