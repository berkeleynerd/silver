# Periodic worker evidence on Linux x86-64

2026-12-17 · [Capability](../../periodic-workers.md) · [Language](../../../language.md#periodic-worker-and-absolute-delay) · [Capacity](capacity.md)

The [delivery record](delivery/README.md) covers the implementation revision,
complete audits, regression coverage and independent review.

## Original programs and tool results

The [record index](records.json) identifies each input and report blob by
the SHA-256 of its **uncompressed** bytes. The [fixture reader](../../../tests/periodic_fixtures.py)
checks those identities. There are 98 distinct compressed blobs. The seven
positive experiments cover the 100 ms example, minimum and maximum positive
Integer millisecond values, multiline trivia, renaming, a null action and
a write. The name `guarded-late` denotes the multiline 5 ms variant.
It contains no late scheduling observation. Each positive has six
SPARK reports, SARIF, the selected Why work orders and both phases of
the indexed ALIs. The unguarded control left a range check unproved
at the addition. Its index retains the original input and diagnostic.

These direct tool probes used the application limits of 1,000 MiB and
100,000 steps without a wall timeout, distinct from the 4,000 MiB and
60 s compiler policy. A successful prover alternative discharges a goal.
Some Alt-Ergo attempts on the guarded probe had high failure status while
CVC5 and Z3 supplied valid alternatives. Their failure cause is unknown.
The guarded direct build used a separate probe project. Its external
observer saw twelve changes in 597 samples.

Run `20261217T011658-8c74f402a62a` subsequently exercised the Silver
driver on all seven positive programs, checking the original snapshots,
compiler configuration, proof output and bounded execution. Five invalid
programs failed before invoking the producer. The [driver tests](../../../tests/test_static_task_execution.py)
check for two threads, process survival and empty output before external
termination. That check alone cannot establish a protected action occurred.

## Silver-compiled sample

Run `20261217T013318-62b256d1b69e` used the compiler built from
`06744235e4` and the three unmodified [sample files](../../../samples/periodic_worker/).
The [product record](product.json) identifies the compiler, snapshots,
configuration, project, protected object code, binder specification,
reports, ALIs, imports, executable and observation. The application
executable hash was also identical on the previous compiler build before
a driver comment and independent checker update.

The [observer](observe.py) reads the first byte of the child process's
`protected_example__gate` symbol at its loaded address. The linked
`signalN` instructions load, invert and write this Boolean. Over 1.25 s
the observer recorded 600 samples and twelve alternating changes, with
no application output. It stopped and reaped the child with SIGTERM.
Sampling can miss transitions and introduces scheduling noise. The
intervals are observations relative to process launch. They do not
measure the worker's origin, latency or worst case.

## Runtime qualification

The pinned [GNAT sources](../../../references/gnat/16.1/gcc/ada/) match
the native and prover runtime sources for the selected time and task
paths. GNAT and GNARL are trusted external libraries. The following
digests identify the reviewed Linux inputs.

| Input | SHA-256 |
| --- | --- |
| libgnarl.a | `0b277da8075d68deaa17bd4c52928b83c9d12653b171993db06801a751e26f37` |
| libgnat.a | `0ad4faf3482b659765f96e1cc6fc3dcb13c7206b6f366d565a5d3d04a78a756d` |
| libc.so.6 | `75c7cfd5d3cbc68681e4729d938adf61c2f671f52af21fc391cd722bb18d9dee` |
| generated s-oscons.ads | `7b306c352094393fefd8337fc28100874077561b600a86a159d1fc5a123fac15` |
| ada__model.mlw | `bb27b8013711690d9ee00e32aa6b37a66294a10b2b55ecdf0626b3a049577657` |

The Ada 2022 D.8 and D.9 rules apply to the selected operations.
`libgnarl/a-reatim.ads` declares the volatile synchronized time input
and the selected overloads. Its body performs checked arithmetic and
conversions. The GNATprove 16.1 `Real_time__model` in
`ada__model.mlw` lines 937–1064 supplies integer scales, predicates and
symbolic bounds sufficient for the five checks. The service implementation
and progress of time remain external.

At elaboration the runtime obtains Tick using `clock_getres` for clock
0. Actual Clock and wait measurements use clock 1, CLOCK_MONOTONIC.
`libgnat/s-c_time.adb` converts a normalized pair of nonnegative seconds
and nanoseconds to ticks. Each intermediate and sum must fit the signed
64-bit duration. For a positive future target the inverse conversion
rounds seconds minus one half to the whole-second part, then uses zero
for an exact second or the analogous nanosecond remainder. No negative
OS timestamp is assumed. See the [clock contract](../../trusted-boundary.md#clock-and-absolute-waits).

On the [Silver executable](product.json), linked disassembly gave the
following offsets. These observations apply to that binary.

| Offsets | Observation |
| --- | --- |
| `50d5`, `50de`, `50e7` | Milliseconds, then Clock, then activation acknowledgement |
| `5109`, `511b`, `5124` | Two subtractions, then signed branch back to the guard on exhaustion |
| `5134`, `5144`, `5153`, `5158` | Addition, absolute delay, protected call and loop back edge |
| `5493`, `5503` | Signed integer scales of a million and a billion |
| `573b`, `5743`, `6cb0` | Absolute_RT mode 2 forwarded to the monotonic delay |
| `6047`–`606c` | Sample clock 1, convert and load the 183-day constant |
| `6098`–`60a7` | Unchecked 64-bit addition, mode comparison and signed minimum |
| `6198`–`61aa` | Compute deadline, branch for a future wait, otherwise unlock and yield |
| `61c0`–`6205` | Convert once, retry the same absolute timespec until status 110 absent an abort |
| `ad10`–`ad15` | Request monotonic time for the condition variable |

The computation corresponds to `libgnarl/s-tpopmo.adb` lines 95–112
and 232–313 with `libgnat/s-osprim.ads` lines 43–55. The library's
unchecked internal addition is distinct from the checked application
operators. Its consequence at late samples is derived in the
[wait argument](../../periodic-workers.md#clock-and-wait-contract).
The glibc condition attribute sets the clock flag, initialization copies
it and timed waiting passes that selection to the futex wait helper.
Successful services without an early timeout are required. The
[environment wait](../protected-entries-570-20261216/repair584/runtime-review.md)
uses a different condition. A worker timeout cannot signal it.

## Controlled service returns

Run `20261217T013757-cad515a111f0` exercised the same executable in
twelve separate children. Only those test children used a
[clock and wait fixture](clock_fixture.c). It supplies nonnegative worker
clock samples and synthetic wait returns over two pipes. It leaves the
mutex held on return. It cannot test the kernel's timer, condition
variable unlock and relock, or scheduler behavior. It is excluded from
the delivered application, compiler and runtime. The unmodified
observation above used no fixture.

The [controller](controlled.py) records each request together with the
protected Boolean before replying. In [each trace](cases.json) the five
columns are request kind (1 for a sample, 2 for a wait), seconds,
nanoseconds, Boolean and supplied reply. A null reply marks a final
observation stopped before the next internal sample. The controller
checks each row and terminates each child externally.

* Starting two or one periods before H produced precisely the two or
  one expected requests and Boolean changes. Starting one nanosecond
  beyond the last permitted start, at H or at U produced none. Each
  exhausted case retained two threads and the expected state over an
  additional 75 ms with no further internal sample.
* At internal samples H, H + 1 and U, a request for H was already due.
  The worker reached the action without a timed wait, including on the
  unchecked wrap path.
* With a zero origin and a sample at 300,000,001 ns, three expired
  100 ms releases each toggled the flag. The next request was 400 ms.
* Waits with fractional parts 0, 1 and 999,999,999 ns retained the same
  absolute pair across zero and EINTR replies. The action occurred
  only after the synthetic ETIMEDOUT. The same retry sequence worked at H.

The [replay script](check.sh) takes a disposable, locally compiled
sample executable path. It builds the test fixture in a temporary
directory and prints the trace. The original run saved that output in
its private workspace. The two setup attempts before this run had no
child execution. One used a Lean-only checkout and the other encountered
the native proof's existing workspace reservation.
