# One worker calling a function under the current profile

[Assessment](../../jorvik-reassessment.md) · [Run receipt](receipt.json) ·
[GNATprove summary](gnatprove.out) · [Package records](package-report.json) ·
[Worker calls](worker.json) · [Linked instructions](linked.txt)

On 2026-12-18 a 1,802-byte Ada/SPARK partition passed GNATprove and
linked on Linux x86-64. **Silver rejects this program.** The experiment
asks whether the pinned profile itself prevents the computation. It
does not qualify a new language form, runtime path or report policy.

[Main](src/main.adb) does nothing. The [specification](src/protected_example.ads)
declares one protected object, an ordinary function and two tasks.
In the [body](src/protected_example.adb), a synthetic feeder offers
alternating codes 101 and 102 into a single slot. A worker takes a code,
calls `Decode` outside the lock and tries to claim the key. The conditional
in `Claim` checks current ownership and the player range under the lock.
There is no text input, session, output or game client.

## Checks and limits

* The [#421 compiler](../integrated-mailbox-602-20261218/delivery/product.md)
  at `d34b71aa4a` accepted the [control](../../../samples/static_task_mailbox/)
  and rejected the proposal with exit 2. Its implementation, proof and
  sample inputs agree with the assessment base `c2c906a228`.
* The two managed tool runs used one worker on CPU 4. All 24 recorded
  input digests matched each other and the files on disk. These include
  the three sources, [indexed project](probe.gpr), [configuration](ravenscar.adc)
  and six runtime files. The 426 configuration bytes match
  [Silver's generator](../../../src/silver.adb#L221-L230).
  The phase-one and final proof ALIs matched byte for byte for Main and
  the package. Both compiled ALIs refer to the same configuration and
  have the same 27 active restriction rows (`RR`) as proof. Usage rows
  (`RV`) differ. The binder includes general protected entries and
  operations and restricted task activation.
* GNATprove FSF 16.1.0 took 19.886 managed seconds. Of the 75 checks
  across six units, **nine belong to this package**. Flow established
  initialization of `Command`, `Request` and `Candidate` and termination
  of `Decode`. Each task had a ceiling and a nontermination check.
  The fifth proof check covered the assignment to `Owner` at 23:22.
  All eight package entities were analyzed. The remaining 66 checks
  concern runtime support. The report identifies the SPARK Off imports.
* GPRbuild took 11.641 managed seconds. In the linked text the entry
  stores its result at `65a7` and clears the flag at `65ad`. The worker
  calls the general protected entry at `6886`, loads its result at
  `68ac`, calls `Decode` at `68b6` and the `Claim` wrapper at `68cd`.
  That wrapper acquires the lock at `6719`. These are static instructions.
  At `6853` the compiler takes the address of a stack slot. On return,
  `688b`–`68a3` test the result pointer and branch to an access check
  failure on null. This generated path is distinct from the worker's
  two source proof conditions. Its validity depends on the compiler,
  the runtime and the lifetime of the caller's result slot.
* The [observer](../ravenscar-feasibility-421-20261122/observe.py)
  saw three threads in all 20 samples over one second, then sent SIGTERM
  and reaped the silent process. There is no observation of receipt, a
  successful claim or progress by either worker.

## What a future report reader must distinguish

The [worker extract](worker.json) records the package ALI rows for this
worker, the entry maximum row and the Why definition's program calls
and check labels. The three direct targets occur in ALI order **Take,
Claim, Decode**. The Why tree and original sites at lines 48–50 give
**Take, Decode, Claim**. Only Take is an entry. The per-entry zero in
`EK_MAX_QUEUE_LENGTH` leaves the positive partition limit of one in
force under the [pinned checker](../protected-entries-570-20261216/repair584/profile-review.md).

There is only one worker locking row, naming Take. The pinned
[flow sets](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow.ads#L120-L161)
identify locking calls by protected object prefix and entry calls by
prefix and entry. The [ceiling analysis](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_generated_globals-phase_2.adb#L3229-L3243)
needs one ceiling per caller and object. That row cannot show whether
Claim was called or in what order. Check ordered sites, target sets,
entry callers and ceiling coverage independently.

The [package extract](package-report.json) retains the SPARK entity map,
analysis status, diagnostics, claims and assumptions. Of 11 claims,
the worker has only `CLAIM_AORTE` (absence of run-time errors). It
references both Effects and AoRTE for all three callees. Worker, Take
and Decode each lack a top-level `CLAIM_EFFECTS`. With `--report=all`,
[initialization](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L2763-L2794)
and [termination](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L6712-L6724)
success messages can set the [unsuppressed message flag](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_error_messages.adb#L573-L598).
That flag prevents [Effects registration](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow.adb#L1759-L1784).
[Dependencies are recorded separately](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-assumptions.adb#L85-L156).
A dependency reference alone proves no effects. Before admission,
derive the exact expected records from the original declarations and
bodies and establish complete flow and effect coverage for every case.
Keep the [current checks](../../../scripts/check_evidence.py#L1586-L1617)
for the forms they cover.

## Reproducing the comparison

Use a bootstrapped Linux checkout with the compiler and Image adapter
built. Consult `python3 scripts/dev.py paths` and the managed run summary
for the installation and reservations. Run `silver check` on each
`main.adb` with its two sibling units present. For direct tool experiments
use a fresh scratch directory with the following layout.

```text
cases/worker-production-io/    copy probe.gpr, ravenscar.adc and src/ here
runtime/                       copy the six named runtime files from Silver src/
```

For each phase use `scripts/dev.py tool` from the installed checkout,
one allowed CPU via `taskset`, `--jobs 1`, the case's absolute `out`
as `--workspace` and a separate `--input` for each of the 11 files under
`inputs_sha256`. Forward the [recorded arguments](receipt.json) after
`--`, giving the absolute project path and letting the runner append
`-j1`. For proof use the installed `image-tools/bin/gnatprove` adapter.
The application settings include 100,000 steps and 1,000 MiB per prover.
These are exploratory invocations of the application tools. They do
not run the Silver compiler validation suite.

Read the package reports in `out/obj/explore/application/gnatprove`
and the binder in `out/obj/native`. Compare the worker's task body
definition using [the Why tree readers](../../../scripts/check_evidence.py#L1280-L1347).
Use `objdump -d --no-show-raw-insn` on `out/bin/native/main` and pass
that executable and a scratch JSON filename to the observer on the
same CPU with a 64 MiB stack limit. Raw digests identify the original
run. Paths, times and linked addresses may differ on replay.

## Independent review and scope

The independent Linux reviewer of [`863052a43c`](https://github.com/berkeleynerd/silver/commit/863052a43cd693d5ce68769ab1501432210be5c7)
found no blocker. The review checked the eleven project and runtime
inputs, ten artifacts, proof ALIs, package extract, observation, fresh
disassembly excerpts and six historical cost rows. The lead confirmed
and incorporated three clarifications. Main and package procedures can
both call protected operations on the environment task. Active
restriction rows matched across proof and compilation, while usage
rows differed. Future
qualification must cover the generated result address on both entry
paths. The package extract was renamed to avoid confusion with a
package manager manifest.

The lead checked the final extracts against the original outputs, both
sets of twelve tool binaries and the linked instructions. The changed
paths are disjoint from all 3,436 tracked inputs in the [#421 comparison](../integrated-mailbox-602-20261218/delivery/input-comparison.json).
No complete compiler proof, Lean build or regression suite was rerun
for this research. No new Silver support is claimed.

| Work | Model and selected effort | Elapsed seconds | Output tokens | Estimated USD | Result |
| --- | --- | ---: | ---: | ---: | --- |
| Profile | GPT-6.3 Astra Extra High | 210 | 7,944 | 1.95 | Distinguished blocked callers from buffered data |
| Composition and follow-up | GPT-6.3 Astra Max | 434 | 5,655 | 1.76 | Identified interference and explained missing Effects claims |
| Delivery costs | GPT-6.2 Sol Extra High | 271 | 12,011 | 0.54 | Compared the six managed checkpoints and reuse conditions |
| Lead, partial through 21:16:59 UTC | GPT-6.3 Astra, effort unavailable | 683 | 26,995 | 6.02 | Checked the worker, linked code and producer records |
| Independent review | GPT-6.3 Astra Extra High | About 120 | Unavailable | Unavailable | Confirmed the recommendation with the clarifications above |

AgentsView supplied the first four model names, output counts and price
estimates including input and cache usage. The review row uses the launch
selection and reviewer timing. Effective effort, backend revisions and
actual billing were unavailable. Durations include waiting and overlap.
Managed tool times are reported separately above.
