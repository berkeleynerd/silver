# Periodic worker capacity on Linux x86-64

The [#420](https://github.com/berkeleynerd/silver/issues/420) form needs at most
**87,746,735 projected bytes per application report** under the
[pinned producer and format assumptions](../../report-capacity.md#retained-data-envelope).
That leaves **180,688,721 bytes** in the existing [268,435,456-byte
buffer](../../../src/silver_library_reports.ads). The expanded ALI reader
uses a fixed 40-word field array on all static task routes. Repetition adds
no source storage, proof sites, task objects or queued releases.

This [#589](https://github.com/berkeleynerd/silver/issues/589) calculation
uses the sources at `fb76e14dc4` and the [Linux producer packet](records.json).
It keeps the earlier [protected](../../protected-objects-report-capacity.md),
[untimed worker](../static-tasks-547-20261215/capacity.md) and
[entry](../protected-entries-570-20261216/README.md#storage-and-execution)
report bounds for their respective inputs. The new ALI storage accounting
below supersedes the six-field layout for those task forms. The source
limits stay unchanged. Authors supply no contracts or extra evidence.

## Source and identities

[Inspect_Tasks](../../../src/silver_output_profile.adb) charges the three
original files, including trivia, to one [source pool](../../../src/silver_application_units.ads)
of `S = 4096` bytes and one 63-operator budget. The two subtractions and
the addition consume three of those operators. The [task reader](../../../src/silver_static_tasks.adb)
selects exactly one single worker and one protected procedure without
parameters, one written call, a null Main and no entry, second worker,
ordinary package state, wrapper or I/O. The action is call-free. It retains
its scalar declarations, conditional statements, assignments and checks
over the full declared cell domains. With no exported subtype, the shortest
private or action-local declaration costs 13 bytes (`A:Integer:=0;`).
For `D` private cells and `L` action locals, `1 ≤ D ≤ D + L ≤ 315`.
The [package pools](../../../src/silver_package_bindings.ads) provide 585
states and 128 routines. [Each worker slot](../../../src/silver_static_tasks.ads)
also holds a period and five source offsets. A positive decimal period has
at most ten digits and fits the pinned 32-bit Integer through 2,147,483,647.
The zero sentinel selects the untimed case.

For byte lengths `P, O, N, T` of the package, object, operation and task,
respectively, reserve the [128 disjoint pragma and keyword bytes](../../protected-objects-report-capacity.md#source-derived-inventories).
Both package and object names appear four times in openings and endings.
Main repeats the package name and the call repeats the object name.
The operation has a declaration, body, closing name and call. The task has
a declaration, body and closing name. Hence

```text
128 + 5P + 5O + 4N + 3T ≤ 4096
P + O ≤ 793       P + O + N ≤ 992       P + T ≤ 1322
```

Thus even the full dotted operation and worker names fit in one source
length. Positions are per physical unit. The [coordinate scan](../../../src/silver_application_report_metadata.adb)
counts CRLF once and advances a tab to the next eight-column stop.
Even the loose bounds `S + 1` for lines and `8S + 1 = 32769` for columns
fit the five-digit parser.

### Owners, claims and dependencies

The [report reader](../../../src/silver_library_reports.adb) and
[task claim policy](../../../src/silver_static_task_reports.ads) resolve
numeric keys within each report. Only the four package owners have
`all` coverage in that report. Five more identities supply references.
The [external specification](../../../references/gnat/16.1/gcc/ada/libgnarl/a-reatim.ads)
locates Clock, `Time + Time_Span`, `Time - Time_Span`, Milliseconds and
Seconds at column 13 of lines 69, 73, 77, 127 and 130 of `a-reatim.ads`.
They add no local claim, timing owner or coverage. Main has its own
one-entity report.

| Owner | Claims | Dependency tokens across its claims |
| --- | --- | ---: |
| Package and singleton | One AoRTE each | 0 |
| Protected procedure | AoRTE and, for a clean flow graph, Effects | 0 |
| Worker | Effects and AoRTE | 6 + 12 |
| Main | Effects | 0 |

There are at most six package claims. The [producer][claims] unions
assumptions per claim. For each of the six callees the worker's Effects
claim needs Effects, and its AoRTE claim needs Effects and AoRTE. None
has a postcondition. Thus **15 new references** accompany the three
procedure references. Both subtractions use the same overload. An accepted
flow advisory can remove the action's own Effects claim while leaving all
18 worker references in place. `List_OK` requires nonempty worker lists.
`Permitted_Reference` and `Complete_Assumptions` constrain the targets,
predicate groups and multiplicities. [Timed policy](../../../proof/Silver/PeriodicPolicy.lean)

The native `Entity_Kind` upper bound is `25 + 128 + 141 + 128 = 422`.
The singleton is 415, the two possible workers are 416–417 and time
operations are 418–422. These are internal ordinals. The extra five
positions add five Boolean cells to an entity set and fifteen to a
three-predicate assumption set. The claim table stays
at seven owners by two predicates including the sentinel row. The seven `Worker_Witness`
ordinals follow the ceiling slot and precede both action-flow selectors.
The untimed scan still uses two witnesses per worker.

## Projected report calculation

Keep the entire [#547 allowance](../static-tasks-547-20261215/capacity.md#projected-report-calculation).
It already charges two workers, two actions, their metadata, two pairs
of declaration checks, receiver flow and output vertices, all scalar
initialization and action sites, statement diagnostics and the shared
operator and filename allowances. Use the maximum private stem `f = 64`.
The following additions deliberately keep the unused second worker's
allowances intact.

| Per application report | Projected bytes |
| --- | ---: |
| Inherited task allowance | 86,946,959 |
| Body range proofs, `5 × (2048 + 2f)` | 10,880 |
| Five external declarations, `5 × 512` | 2,560 |
| New dependency tokens, `15 × 96` | 1,440 |
| Additional variable flow, `3 × 7 × 4 × (1024 + 2f + 2S)` | 784,896 |
| **Total** | **87,746,735** |

* The [task translator][task] traverses the body statements and declarations
  and adds one ceiling check for the sole reachable object and a false
  postcondition for normal termination. The [selected expression path][expr]
  translates the time constructors and operators using the runtime model.
  One range result is required at each constructor selector dot, each
  subtraction and the addition. Clock produces a Time, the comparison is
  intrinsic and the delay reads the assigned Time directly. There is no
  extra explicit conversion, assertion, variant or argument copy-back.
  The two declaration witnesses and five body witnesses have separate
  [obligations](../../../proof/Silver/PeriodicObligations.lean). The
  [driver](../../../src/silver.adb) disables inlining and loop unrolling.
  One check ID and kind give one retained record even if prover work
  splits. No count depends on iterations or on how often a wait retries.
* Each additional proved record has the fixed `VC_RANGE_CHECK` rule and
  `range check proved` message. Substituting these and two 64-byte stems
  with `.adb` in the [maximal record schema](../../../tests/test_capacity.py)
  gives 1,436 bytes including indentation and separators, below 2,176.
  This allows full-width positions and IDs, all four statistics entries
  and the longer status alternatives. A fixed external entity has one
  location, a 12-byte filename and at most 26 encoded name bytes, including
  the escapes in a quoted operator. The [metadata ledger](../../report-capacity.md#retained-data-envelope)
  covers the single location structure and numeric key within 512 bytes,
  numeric premise tokens within 96 each and up to 32 timing keys per
  analyzed owner. The new tokens extend two existing rules.
* Charge `Period`, `Next` and `Clock_Time` in all seven previously budgeted
  scopes, even though only five application owners remain. Keep four
  whole-variable allowances per scope for unused variable, unused initial
  value, unwritten export and positive initialization, each with two
  file or trace prefixes and two source lengths for names. The fixed
  locals are initialized and read. [Delay flow][delay] marks the statement
  potentially blocking and uses Next and the synchronized clock input
  at one vertex. The only global output of the worker is the entire
  receiver. Neither a clock read nor a time computation adds a writable
  actual or hidden global output. The inherited two statement records per
  source byte and [reassociation allowance](../../scalar-expression-calls-report-capacity.md)
  still cover the original syntax. The extra space grants no diagnostic
  waiver. Task-route flow advisories remain confined to the action.

The driver consumes package and Main through the same [static buffer](../../../src/silver_report_storage.ads)
in sequence. Main belongs to the task audit even though its statement is
null. The [six support sources](../../../src/silver_libraries.ads) retain
six 16,384-byte snapshot slots. Their [four reports](../../../src/silver_libraries.adb)
reuse one separate local 262,144-byte buffer. The [fixed producer ledger](../../report-capacity.md#retained-data-envelope)
gives 151,552 bytes for IO, 95,232 for Arguments and 65,536 for each
interface. Allowing the full runtime domain four times gives **176,542,046
projected bytes** across the six reports, `2 × 87746735 + 4 × 262144`.
Time operations come from the GNAT runtime outside these Silver units.

### Check against the producer packet

The [projection](../../../src/silver_report_projection.adb) consumes the
complete raw JSON and replaces only immediate `check_tree` values on root
proof and flow records with `{}`. All other bytes, including whitespace,
stay in the audit input. The [64-level limit](../../../src/silver_report_projection_types.ads)
also applies inside the replaced values. The automatic goal, prover and
attempt structure is unchanged. More sites and alternatives add siblings.
Competing prover reason text can have [unbounded length in the format](../../report-capacity.md#why-a-larger-raw-buffer-was-insufficient).

For the [recorded probes](records.json), all 98 distinct input and report
blobs matched their decompressed SHA-256 names. For the 42 successful
`.spark` files I matched the decoded tree values to the flow and proof
arrays and subtracted each original value's byte span less two. Maximum
observed nesting was seven. Main was always 1,019 bytes, with no tree.
Each package had nine identities, four covered, six claims, 18 references,
seven worker proofs and no flow rows. The action and singleton can require
additional scalar checks on other sources.

| Linux probe | Package raw | Package projected | Six raw | Six projected |
| --- | ---: | ---: | ---: | ---: |
| guarded | 14,587 | 10,799 | 136,470 | 70,525 |
| guarded-min | 14,653 | 10,799 | 137,716 | 70,525 |
| guarded-max | 14,635 | 10,799 | 138,085 | 70,999 |
| guarded-late | 14,637 | 10,799 | 135,868 | 69,911 |
| guarded-null | 14,621 | 10,801 | 137,529 | 70,393 |
| guarded-write | 14,637 | 10,799 | 137,692 | 70,517 |
| guarded-other | 14,687 | 10,867 | 137,718 | 70,582 |

These measurements check the calculation method. The split-expression
case `guarded-late` provides source layout evidence. The unguarded control
failed a range obligation and contributes no successful report set.

## ALI records and paths

The [native reader](../../../src/silver_static_task_evidence.adb) compares
phase-one and final ALIs byte for byte, two open streams for one unit at a
time. It requires the indexed unit headers, shared specification checksum,
matching supported release and final marker. The unit roots and procedure
have empty direct target sets. The protected instance has default priority.
The [periodic census](../../../proof/Silver/PeriodicAli.lean) uses eleven
flags for the package. Main requires only its own empty proof-dependency
row from this census.

| Selected package rows | Fields per row, including `GG` | Contents |
| --- | ---: | --- |
| Unit and action proof dependencies | 4 each | Two empty sets |
| Worker instance | 5 | Anonymous task type, task object, count one |
| Worker direct calls | 10 | One action and five distinct time callees |
| Worker proof dependencies | 5 | Milliseconds alone |
| Worker locking call | 5 | Task type, object and action |
| Worker globals | 39 | Proper and refined inputs are object and Clock_Time. Both outputs contain only the object. No entry call, suspension object or unsynchronized access. |
| Remote and preinitialized states | 4 each | Clock_Time |
| Volatiles | 14 | Object and Clock_Time in both asynchronous sets, empty effective sets |
| Synchronized objects | 6 | Object, task object and Clock_Time |

The five worker records follow the order shown. Within a set the
[cardinality and member checks](../../../proof/Silver/PeriodicAliGroups.lean)
permit either input order and any permutation of the callees. The
proof-dependency row and direct calls describe different producer sets.
A comparison or delay statement adds no direct callee. Each `p__o`,
`p__oT__n` and `p__tTK` occupies at most 795, 997 and 1,326 bytes
respectively by the source inequalities. The longest time symbol,
`ada___ada__real_time__milliseconds`, has 34 bytes. All selected words fit
`Max_Word = S + 16 = 4112`. A long word carries an overflow flag so its
truncated prefix cannot equal a selected name.

The [field count](../../../proof/Silver/StaticTaskAliBytes.lean) saturates
at 40, one beyond the widest exact periodic row. A longer row cannot pass
a 39-field equality. Unselected rows can be longer, including the
53-field package globals in `guarded`. The scanner reuses slot 40 and
continues feeding every complete word from the sixth onward to the
entry-tail scanner. This preserves the [untimed entry checks](../protected-entries-570-20261216/README.md#storage-and-execution)
without storing a whole line or file.

* The array has `40 × 4112 = 164480` character bytes, an increase of
  139,808 from six slots. The saved kind and target bring the line
  payload to 172,704. The parser release and the two releases in
  `Assess` add three more words for 185,040 character bytes in these
  declared objects. This excludes tags, lengths, checksums, alignment,
  paths, expression temporaries and other call frames.
* As an ABI check, the Linux x86-64 object from managed build
  `20261217T010638-0888003c70ce` had the same reader source bytes.
  Its `readelf --debug-dump=info` sizes were 4,120 for Word, 8,248 for
  Globals_Tail, 173,056 for Line and 4,192 for Parser. The `Read_Unit`
  prologue reserved `0x2b568` (177,512) bytes besides saved registers.
  These observations concern `silver_static_task_evidence.o` with SHA-256
  `9814f7e2c020b33d6f5cc25ea42f43272ba902b1753cb71ff7e5c720a96120f0`.
  The two unit reads run sequentially, separately from the support report
  scan. The [64 MiB compiler stack guidance](../protected-objects-508-20261211/stack/README.md)
  comes from earlier bounded probes. Sufficient stack is still required
  throughout parsing, evidence checks and tool invocation.

The [filename ledger](../package-artifact-names-20261211/README.md#physical-package-components)
applies. The [physical stem](../../../src/silver_application_report_metadata.ads)
is the lowercase package name through 64 bytes or `pkg_unit` above it.
Private source components need at most 68 bytes, indexed ALIs 70, reports
72 and flow traces 90. A Why basename over 54 bytes becomes 20 hexadecimal
SHA-1 digits, a hyphen and its final 33 bytes. The `.gnat-json` component
then occupies 64. The [independent checker](../../../scripts/check_evidence.py)
resolves those names, checks full theory identities and compares the
worker witnesses with the original Why work orders, reports and SARIF. The caller's
original siblings keep the full stem. A 255-byte component filesystem
can hold 251 stem bytes plus `.ads` or `.adb`. The existing premises of
usable author paths and stable, distinct producer artifacts still apply.

For the [standard layout](../../../scripts/platforms.py), let `R` count
the bytes of `Root_Directory`. The [bootstrap](../../../scripts/bootstrap.py)
reserves 45 bytes after the workspace for library evidence. Its separate
16,384-byte command check counts the quoted context, settings, Alire
executable, Image adapter and root paths plus 512 bytes of reserve.
Each of the five paths is at least `R` bytes. The two paths under
`.tools` add more than the one byte saved compared with `.silver`. Thus
`5R + 512 ≤ 16384`, so `R ≤ 3174`. Adding `/program-XXXXXX` gives a
workspace length of at most 3,189. The longest selected task ALI suffix,
`/obj/gnatprove/phase1/` plus the indexed component, needs at most 92
bytes. The package report suffix needs 87. Both fit the [4,096-byte
path domain](../../../src/silver_platform.ads). The period and logical
entity names add no command arguments.

The independent checker keeps full files, parsed rows and proof trees.
Its task work-order decoder and traversal use explicit stacks for nested
Why terms. The projected report bound and JSON depth rule apply to the
native SPARK report reader. Disk space, memory and time for complete
reports, ALIs, Why orders, sessions, SARIF, logs, generated files and the
external tools remain separate requirements. The driver requests one
proof or build worker, 100,000 proof steps, `--timeout=0` and
`--memlimit=1000` per solver. These settings provide no overall search,
elapsed-time or process-memory bound.

## Execution storage and scheduling

The [same configuration](../../protected-objects-report-capacity.md#producer-and-audit)
selects Jorvik with seven restrictions and sequential elaboration for both
tools. The [restricted runtime][stages] activates one worker after library
elaboration. The worker initializes Period and Next before acknowledging
activation. Main can run after that acknowledgement. The environment and
worker are the only two application contexts. Clock and delay occur outside
the lock. At most one wait or protected call is in flight, with one active
action at most, no nesting, no entry queue and no list of missed periods.

Let `p = 1000000 × period_ms` nanoseconds, `U = 2^63 − 1`,
`M = 15811200 × 10^9`, `H = U − M` and `s` be the initial signed Time.
The [guard](../../../proof/Silver/PeriodicTime.lean) admits a successor
exactly when `Next ≤ H − p`. It increments the prior deadline even
when execution is late. For every finite prefix the number of submissions
is at most `floor(max(0, H − s) / p)`, at most **18,430,932,873,709**
over the full signed domain and all admitted periods. This is
[mathematical accounting](../../../proof/Silver/PeriodicHistory.lean).
This maximum takes `s = −2^63` and `p = 1000000`. The worker retains only
the current deadline and constant period.
A failed guard leaves Next fixed and later iterations only check the guard.
They can consume a CPU and starve Main. A late worker can process successive
due targets individually. No fairness, eventual release, deadline, bounded
lateness or privileged dispatch is assumed.

| Resource | Basis on the selected Linux GNAT 16.1 target |
| --- | --- |
| Worker state | The two [64-bit time values][time] need 16 bytes of scalar payload. The task record, including its control block, uses 3,504 bytes at the [reviewed ABI](../static-tasks-547-20261215/capacity.md#binder-and-worker-resources). The runtime copies at most 256 bytes of task image. |
| Protected storage | The [procedure-only protection record][protection] uses 112 bytes at that ABI. Allowing eight bytes per scalar including alignment gives `112 + 8D ≤ 2632` for the object and at most `8L` for action-local scalar payload with padding. Locals are reused on return. |
| Worker primary stack request | With binder sentinel −1 the [default][defaults] is 2,097,152 bytes. [Thread creation][threads] adds the [alternate stack allowance][alternate] of 32,768 for a request of **2,129,920 bytes**. |
| Initial secondary stacks | The native unit row `T 1 1` and the environment give two binder pool elements. The [runtime][secondary] starts each with 10,240 bytes of payload, **20,480 bytes** together, and allows growth. |
| Timed wait | [Timed_Delay][timed] reuses the task's lock and condition variable. Four local Duration values and one [timespec][timespec] account for 48 bytes of value payload on this ABI, excluding parameters, other locals, conversions and callees. The same absolute request survives retries. |

In the [guarded probe](records.json) built in run
`20261217T005104-e3658e1fadb5`, the binder sets locking, dispatching
and elaboration policies C, F and S, Detect_Blocking to 1 and default
stack size to −1. It allocates two secondary stacks. The executable's
SHA-256 matched the packet's observation. Its ELF symbols give 20,640
bytes for `ada_main__sec_default_sized_stacks` including overhead, 3,504
for `protected_example__producer`, 120 for the one-field
`protected_example__gate` and eight for `ada__real_time__tick`.
The worker stores both time values before activation acknowledgement and
branches back into the same frame after either guard failure or protected
return. These are probe observations. The estimates exclude complete frame
sizes, environment stack, guards, TLS, signal handling, runtime and OS
storage. Successful setup and enough storage throughout remain target
requirements.

The [static task assumptions](../../trusted-boundary.md#static-task-boundary)
include exclusion and the [separate qualified environment wait](../protected-entries-570-20261216/repair584/runtime-review.md#storage-and-environment).
The activation count is rechecked. After Main the restricted master sleeps
once on its own condition variable. Worker timed retries do not signal
that condition. Default priority 48 and the conservative static comparison
97 ≤ 97 confer no OS scheduling guarantee.

Successful clock setup, normalized representable nonnegative monotonic
samples, correct absolute timeouts and lock, wait, relock and yield
services are runtime premises. For a future target `t`, the internal
sample `c` satisfies `c < t ≤ H` and `t ≤ c + p ≤ c + M`. The
[runtime cap][cap] cannot shorten it. For `c > H` every admitted target
is due. The late case relies on the selected Linux implementation's
unchecked addition, signed minimum and bypass for an expired target. The
internal sum `c + M` can exceed signed Time. No preemption bound follows
from the author guard. A zero or interrupted return from the timed wait
causes a retry under the qualified service assumptions. Resource or service
failure can instead cause abnormal startup, invalid readings, early return,
stall, exception or worker loss. Process persistence cannot certify an
effect. Such failures supply no proof or membership decision. This account
makes no macOS measurement and supplies no substitute for obligation
discharge, source correspondence or the delivery validation.

[claims]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-assumptions.adb#L85-L190
[task]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L6350-L6454
[expr]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-expr.adb#L26435-L26480
[delay]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-control_flow_graph.adb#L2271-L2334
[stages]: ../../../references/gnat/16.1/gcc/ada/libgnarl/s-tarest.adb
[time]: ../../../references/gnat/16.1/gcc/ada/libgnarl/a-reatim.ads
[protection]: ../../../references/gnat/16.1/gcc/ada/libgnarl/s-taprob.ads
[defaults]: ../../../references/gnat/16.1/gcc/ada/libgnat/s-parame.adb
[threads]: ../../../references/gnat/16.1/gcc/ada/libgnarl/s-taprop__linux.adb
[alternate]: ../../../references/gnat/16.1/gcc/ada/libgnarl/s-osinte__linux.ads
[secondary]: ../../../references/gnat/16.1/gcc/ada/libgnat/s-parame.ads
[timed]: ../../../references/gnat/16.1/gcc/ada/libgnarl/s-tpopmo.adb
[timespec]: ../../../references/gnat/16.1/gcc/ada/libgnat/s-c_time.ads
[cap]: ../../../references/gnat/16.1/gcc/ada/libgnat/s-osprim.ads
