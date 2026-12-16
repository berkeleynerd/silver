# Static task capacity on Linux x86-64

For the [#547](https://github.com/berkeleynerd/silver/issues/547) forms below,
**86,946,959 bytes per projected application report** suffice under the
[pinned producer assumptions](../../report-capacity.md#retained-data-envelope).
The existing 268,435,456-byte buffer has **181,488,497 bytes** to spare.
The source, runtime and file bounds below are inputs to
[#550](https://github.com/berkeleynerd/silver/issues/550). They establish no
new admission, discharge or scheduling guarantee. The
[finite protected route](../../protected-objects-report-capacity.md) keeps
its own bound and rules.

## Source and simultaneous state

The [bundle](../../../src/silver_application_units.ads) holds the original
package specification, body and Main in **one** `S = 4096` byte pool, including
trivia. The arithmetic and concatenation budget is 63 across those files.
[Inspect_Tasks](../../../src/silver_output_profile.adb) reads the protected
declaration and body directly and checks every operation has a caller.
The [two suffix readers](../../../src/silver_static_tasks.adb) require
`W ∈ {1, 2}` visible single tasks, each with its matching body in order.
Each body has exactly one unconditional outer loop with one direct
parameterless protected procedure call. Main imports just the package and
executes `null`. There are no other application units, wrappers, exported
constants or subtypes, ordinary state, task locals, getters, entries, nested
calls or I/O. The two-task limit bounds activation and contention while
exercising both a shared procedure and distinct procedures on one object.
It is a Silver scope choice.

* There are `A` protected procedures with `1 ≤ A ≤ W ≤ 2`, no explicit
  formals and exactly `W` written calls. The package owns `2 + A + W ≤ 6`
  entities including the root and singleton. Main owns one. There is one
  application dependency from Main to the package, plus the package body's
  dependency on its specification. No elaboration code acquires the object.
* Let `D` count initialized private fields and `L` initialized scalar locals
  across all operations. Each has its own name, colon, predefined mark,
  assignment token, nonempty value and semicolon. Both marks use seven
  bytes. A declaration as short as `A:Integer:=0;` costs 13 bytes.
  Thus `1 ≤ D ≤ D + L ≤ floor(S / 13) = 315`. In particular the
  [585 state and 128 routine slots](../../../src/silver_package_bindings.ads)
  suffice. The [worker table](../../../src/silver_static_tasks.ads) has two
  rows of original spans and target ordinals.
* There are at most three application execution contexts, including the
  environment. Each worker can have one call outstanding. At most one
  protected action can execute, with one other worker waiting on that
  object while it is occupied. A scheduler may delay either worker
  indefinitely. There are zero entry queues, no request backlog in source
  state and no nested application lock. Locals belong to the current action.
  The call returns and releases the lock before the next iteration. Repeating
  the loop preserves the bound on active author frames and creates no history,
  heap object, new task or additional proof site.

## Names and evidence identities

Write `P` and `O` for package and object name lengths and `Nᵢ`, `Tⱼ` for
procedure and worker name lengths in bytes. The
[#417 disjoint reservation](../../protected-objects-report-capacity.md#source-derived-inventories)
of 128 keyword and pragma bytes still applies. Package spec, body and
Main contribute five package names. The protected pair contributes four
object names, and each call repeats the object name. A procedure occurs
in its declaration, opening, closing and at least one call. A worker occurs
in its declaration, opening and closing. Hence

```text
128 + 5P + (4 + W)O + 4 Σ Nᵢ + 3 Σ Tⱼ ≤ 4096.
```

Dropping other nonnegative terms gives `P + O ≤ 793`, `P + O + Nᵢ ≤ 992`
and `P + Tⱼ ≤ 1322`. Thus the producer words `p__tTK` and `p__oT__n`
use at most 1,326 and 997 bytes. They fit the
[4,112-byte word buffer](../../../src/silver_protected_report_evidence.adb).
The bounds apply to selected words. A full ALI row can repeat names.
Check the count-one task instance against the unsuffixed object and the
`TK` owner, one direct edge and one locking triple per worker and one
default-priority protected instance in the package. Package elaboration,
operations and Main have empty direct target sets. Scope references in
Main's ALI have no call multiplicity. Keep the two phase copies, version
and common spec dependency checks. The [resolved fixtures](review-checks.txt)
exercise both sharing patterns.

The [physical stem rule](../package-artifact-names-20261211/README.md#physical-package-components)
limits the private stem to `f ≤ 64` bytes, including the `pkg_unit` choice.
Author sibling filenames still need usable paths. On a 255-byte component
filesystem the lowercase stem plus `.ads` or `.adb` fits through 251 bytes.
The [Why filename constructor][why-file] uses the full external name through
54 bytes before `.gnat-json`. Longer names use 20 hexadecimal SHA1 digits,
a hyphen and the last 33 bytes of the external name. An auditor selecting
these files must accommodate shortening and check the full identities inside.
The producer's file uniqueness and the stable workspace remain assumptions.
Neither the physical stem nor a runtime thread label identifies a source owner.

## Projected report calculation

This uses the [#417 calculation](../../protected-objects-report-capacity.md#per-report-calculation)
and its [independent arithmetic](../protected-objects-508-20261211/integration-review/capacity-review-513.md).
Keep its ordinary scalar sites, operators, statement diagnostics, name and
filename allowances, receiver names, qualified routine metadata, singleton
and component initializers. Those terms also overcharge several absent
forms. The [producer][generate] visits each analyzed body separately with
inlining and loop unrolling disabled. Even two callers of one procedure
leave one operation body and one [initializer traversal][components].
The three terms replaced below are the hidden-output record schemas,
Main's ceiling and the receiver-specific flow allowance.

| Per application report, replacing those three terms | Projected bytes |
| --- | ---: |
| Inherited terms, `265326519 − 173107880 − 6144 − 6251904` | 85,960,591 |
| Output schemas and file prefixes, `2 × 7 × (768 + 2 × 64)` | 12,544 |
| Worker metadata, `2 × (65536 + 4S)` | 163,840 |
| Worker proof records, `4 × (2048 + 2 × 64 + S)` | 25,088 |
| Concurrent object flow, `4 × 7 × 3 × (1024 + 2 × 64 + 2S)` | 784,896 |
| **Total** | **86,946,959** |

* In #417's `(K + 7) C (768 + 2P)` term the writable ordinary state count
  `K = 0` and the number of procedure call statements `C = W ≤ 2`.
  Use the actual physical stem limit for the two file and trace prefixes.
  Even retaining all five external and two receiver allowances per call
  overcounts this route. Only the protected receiver is passed, as one
  whole object outside the action. The previous qualified target and
  callee payload charges still apply.
* Per worker, reserve the entire
  [fixed metadata allowance](../../report-capacity.md#retained-data-envelope)
  plus four source lengths for names and file fields. The added scope needs
  one entity with one physical location, one coverage row, at most two
  claims, three dependency tokens and at most 32 timing keys. Dependencies
  and timing owners use numeric IDs. There are at most
  `2 + 2A + 2W ≤ 10` package claims and at most six
  dependency tokens in their premise sets. Each worker's Effects claim
  uses the target's Effects. Its AoRTE claim uses that target's Effects and
  AoRTE. No author Post token applies. Check each owner separately even
  when the targets coincide. These are capacity maxima. For example,
  [flow registration][flow] tests the owning graph's
  [error or warning flag][flow-flag] before adding Effects. An unused
  assignment warning in an action can remove that action's Effects claim
  while its caller's two dependency sets still mention those effects.
  [Claim construction][claims] · [Serialized fields][json]
* The [task translator][task-vcs] prepends the ceiling check and attaches
  the false task-end postcondition to the task declaration. The
  [ceiling traversal][ceiling] has one reachable object for each worker
  and none for Main or an action. This gives one
  `VC_CEILING_PRIORITY_PROTOCOL` and one `VC_TASK_TERMINATION` per worker.
  The successful [messages][messages] use the selected object subject and
  fixed nontermination text. The [#417 maximal-width schema](../../../tests/test_capacity.py)
  takes 1,360 bytes for the longer ceiling rule and message before the
  subject names, with Main filenames. Reserve 2,048 fixed bytes plus two
  full physical stems and one source length per record. There are no task
  actual conversions, loop bounds, variants, assertions or local initializers.
  Arithmetic and branch obligations remain attached to their original
  operations. The [driver][generate] writes a per-entity Why file when the
  registered VC count increases. An operation may have zero checks.
* Charge each of the singleton and two task objects in **every** one of
  the seven scopes. As in #417, allow unused variable, unused initial
  value, unwritten export and positive initialization once each per
  whole variable and scope, with two file prefixes and two full source
  lengths per record. The field grouping, initialization set and special
  handling of concurrent self are unchanged. The separate call-output
  term covers ineffective output vertices. The inherited two fixed flow
  records per source byte cover ordinary statement and dead-code shapes
  at the new loop and call sites as well. There is no guard, local or
  explicit contract in either task. [Flow passes][flow] exclude tasks
  from subprogram termination and [treat tasks as effectful][task-effects].
  The [concurrency pass][sharing] has no entry, suspension object or
  unsynchronized application access here. An unresolved check cannot
  count as a successful report, even on a zero tool exit.

The driver reuses one [static application buffer](../../../src/silver_report_storage.ads)
for package and Main. The task package's null Main belongs to this unit
audit. The standalone null recognizer has a separate raw policy.
The [four support reports](../../../src/silver_libraries.adb) reuse a
separate local 262,144-byte buffer. The unchanged support sources are
selected by `-U` even without a caller. The [fixed site ledger](../../report-capacity.md#retained-data-envelope)
gives 151,552 bytes for IO, 95,232 for Arguments and 65,536 each for the
two interfaces. Using the full runtime buffer four times gives a conservative
**174,942,494 projected bytes** across all six files,
`2 × 86946959 + 4 × 262144`, read sequentially.

### Stored files and a cross-check

The [streaming projection](../../../src/silver_report_projection.adb)
validates the complete JSON and replaces only immediate `check_tree` values
of records in the root `proof` and `flow` arrays by `{}`. All other bytes
remain, including whitespace. The [64-container limit](../../../src/silver_report_projection_types.ads)
applies while reading discarded values too. The task checks use the same
automatic per-check goal and attempt layout. Neither source loop iterations
nor the number of attempts adds nesting. A competing prover's reason text
inside a tree has [no format-level length bound](../../report-capacity.md#why-a-larger-raw-buffer-was-insufficient).
Original files remain intact. Disk for complete raw reports, ALIs, Why
inputs and sessions, SARIF, traces, logs and build products is an independent
resource premise.

All 18 retained `.spark` files matched the [run hashes](records.json).
For each ASCII fixture the calculation matched the tree values against
the parsed flow and proof records and subtracted the exact
original value lengths less two bytes per replacement, without reformatting.
Main was 1,019 bytes in both forms. The maximum observed nesting was seven.
These measurements check the accounting method on the fixtures.

| [Linux case](README.md) | Package raw | Package projected | Six raw | Six projected |
| --- | ---: | ---: | ---: | ---: |
| Single | 10,380 | 8,194 | 131,788 | 67,550 |
| Pair | 19,447 | 15,093 | 141,304 | 74,939 |
| Shared | 15,344 | 12,062 | 137,061 | 71,658 |

## Binder and worker resources

The indexed project and compiler-owned Ravenscar and sequential configuration
are shared through proof and native compilation. The binder consumes the
native ALIs. The [recorded binders](records.json) have locking policy `C`,
dispatching policy `F`, elaboration policy `S`, `Detect_Blocking = 1` and
no priority or stack override. [GNAT expansion][task-create] selects
`Create_Restricted_Task_Sequential`. The [binder][activation] invokes
`Activate_All_Tasks_Sequential` after library elaboration. In the
[restricted runtime][chain], creation records at most two chain
members. [Activation][activate] creates the threads, counts outstanding activations
and waits for that count to reach zero. A worker can start its loop while
another is completing activation. Main follows successful activation.
After Main returns, `Finalize_Global_Tasks` sleeps the environment in
`Master_Completion_Sleep`. The observed external stop supplies no evidence
of normal completion or fairness.

| Resource on the pinned Linux target | Derivation for at most two workers |
| --- | --- |
| Primary worker stack requests | The [task expansion][task-record] supplies unspecified size. [Child task initialization][init] applies `Adjust_Storage_Size`. The [runtime][defaults] selects 2,097,152 bytes with the binder sentinel `-1`. [Thread creation][pthread] adds the [32,768-byte alternate stack allowance][alternate] before `pthread_attr_setstacksize`. The request is **2,129,920 bytes per worker**, at most **4,259,840 bytes** together. |
| Initial secondary stacks | The [frontend][stack-count] charges one default primary and secondary stack to each single task with no size aspect. [Restricted allocation][stack-register] and the [native ALI writer][stack-ali] give the package row `T W W`. The [binder][stack-binder] adds one environment stack to the unit counts and [emits a pool][stack-pool] of `W + 1 ≤ 3`. The [runtime defaults][secondary] give 10,240 bytes of initial payload each, at most **30,720 bytes** together. The observed arrays occupy 20,640 or 30,960 bytes including record overhead. The runtime permits further chunks. |
| Worker objects | With this profile the [generated task record][task-record] contains the task ID and a static [`Ada_Task_Control_Block (0)`][atcb]. This target allocates primary stacks through pthreads and uses the binder pool. No entry family, size, priority, CPU or other aspect adds a field. Names are [copied][image] to the fixed task image up to 256 bytes (`s-parame.ads` 171). The reported target layout is 3,504 bytes per record, or 7,008 bytes for two at that ABI. |
| Protected storage | GNAT copies the [private fields][object-fields] and appends one [protection record][object-lock]. With the pinned natural layout, the two pthread lock fields occupy 56 and 40 bytes, two Integer priority fields fit eight and the owner pointer uses eight. Allow 112 bytes for that record and eight bytes per scalar including alignment. This gives `112 + 8D ≤ 2632` bytes for the object under that layout. The one-cell fixtures report 120 bytes. |

The object estimates assume the selected GNAT x86-64 ABI, 32-bit Integer,
Boolean no larger than Integer, eight-byte pointers and ordinary sequential
field alignment up to eight. The layout inputs are the installed
`s-oscons.ads` 464–469, `s-oslock.ads` 40–58, `s-osinte.ads` 658–662,
`s-taspri.ads` 68–71 and `s-taprob.ads` 216–240.
The [hash record](records.json) identifies the toolchain, runtime archives,
principal runtime sources and observations. The producer sources linked here
use the [same pinned revisions](../../report-capacity.md#for-loops-and-integers-extension)
as the earlier report review. They describe the source and ABI assumptions
behind the estimates. No binary-source attestation is implied.

### Environmental assumptions

The runtime must provide successful initialization, activation, lock and
unlock, visibility of updates, and the specified finalization wait.
[System][system] and [protection initialization][protection] give default
priority 48 and ceiling 97. The [producer][priority] uses the conservative
task upper bound `97 ≤ 97`. On the observed unprivileged route, the
[runtime capability test][privilege] and [lock implementation][lock]
give mutex exclusion without privileged ceiling
enforcement. The [observations](README.md#binder-runtime-and-measured-sizes)
were on one guest CPU under `SCHED_OTHER`. Safety requires mutual exclusion
and the static ceiling inequality. The estimates promise no particular CPU
assignment, fairness, response time, completion deadline or hard real-time
dispatch.

The host must permit up to three application threads, their stacks and
guards, TLS, task control and runtime storage, signal handling and any
runtime or OS allocations. The worker requests and initial chunks do not
measure the high-water demand of generated frames, activation, protected
actions, locks or the environment. Sufficient stack throughout execution
remains a target premise. In particular an 8 MiB process soft limit in the
fixtures does not size the individual worker stacks. A failed thread
creation can raise `Program_Error` in `Activate_Tasks`. Resource failures
cannot establish successful execution or change source membership.

Compiler stack, prover memory, time and workspace capacity are separate.
The [64 MiB Linux compiler stack guidance](../protected-objects-508-20261211/stack/README.md)
comes from bounded tests. The [package driver](../../../src/silver.adb)
uses one proof or build worker, no inlining or loop unrolling, a 100,000-step
setting, `--timeout=0` and `--memlimit=1000`. The [experimental probes](README.md)
used four managed workers under guest affinity 0–3. Neither count limits
the number of running application tasks. This analysis establishes no
whole-process memory bound, solver completion bound, macOS measurement or
replacement for the required full-domain proof and native audit.

[why-file]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L316-L345
[generate]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L507-L610
[json]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L351-L383
[task-vcs]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L6346-L6459
[components]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L4378-L4430
[priority]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L524-L575
[ceiling]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L743-L859
[messages]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_error_messages.adb#L4778-L4783
[flow]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow.adb#L1746-L1784
[flow-flag]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_error_messages.adb#L594-L601
[task-effects]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L141-L147
[sharing]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L5927-L6351
[claims]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-assumptions.adb#L116-L190
[task-record]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/exp_ch9.adb#L11640-L12010
[task-create]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/exp_ch9.adb#L14270-L14326
[object-fields]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/exp_ch9.adb#L8811-L8926
[object-lock]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/exp_ch9.adb#L8973-L9070
[stack-count]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/exp_ch3.adb#L7407-L7437
[stack-register]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/exp_ch3.adb#L7896-L7924
[stack-ali]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/lib-writ.adb#L676-L687
[stack-binder]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/bindgen.adb#L2486-L2501
[stack-pool]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/bindgen.adb#L2844-L2862
[activation]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/bindgen.adb#L1192-L1209
[chain]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-tarest.adb#L605-L667
[activate]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-tarest.adb#L288-L437
[init]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-taskin.adb#L148-L162
[defaults]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnat/s-parame.adb#L40-L66
[pthread]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-taprop__linux.adb#L895-L940
[alternate]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-osinte__linux.ads#L326-L331
[secondary]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnat/s-parame.ads#L92-L98
[atcb]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-taskin.ads#L990-L1181
[image]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-tarest.adb#L539-L556
[system]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnat/system-linux-x86.ads#L105-L112
[protection]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-taprob.adb#L66-L79
[privilege]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-taprop__linux.adb#L220-L247
[lock]: https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/libgnarl/s-taprop__linux.adb#L356-L484
