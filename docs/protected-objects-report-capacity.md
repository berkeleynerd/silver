# Protected objects — source, report ownership and capacity

For an application with a protected singleton, **265,326,519 bytes per retained
application report** fit the existing **268,435,456-byte buffer** with
**3,108,937 bytes** to spare. This calculation uses the source grammar and the
pinned producer's report shapes. The earlier 264,041,915-byte bound covers
ordinary package applications.
[Protected-object rules](protected-objects.md) · [Ordinary package envelope](procedure-runtime-effects-report-capacity.md)

## Source-derived inventories

Let `S = 4096`. Count the three original input files once, including trivia.
The shared arithmetic/concatenation budget is 63. The selected grammar has one
package, one public protected singleton, its ordered signatures/completions,
initialized private scalar components, optional ordinary package routines and
Main. A protected body contains no calls. An ordinary procedure may wrap a
protected call. Main is the single application task context. These source
properties matter to both multiplicity and report ownership. [Bundle and spans](../src/silver_application_units.ads) · [Admission design](protected-objects.md)

| Inventory | Sufficient storage and charge to original bytes |
| --- | --- |
| Component and ordinary package-state declarations | A jointly indexed pool of `floor(S/7) = 585` cells. The shortest scalar declaration is `A:T:=0;` using an earlier one-letter subtype. Allocate one cell per declaration and identify it by its owner. |
| Formal slots | `floor(S/7) = 585` logical explicit formals, including protected, package and Main-local forms. Each owns its preceding delimiter and at least the bytes in `(X:in T`. A spec/body pair can share the slot with separate name/type spans. Zero-parameter signatures use an empty slice. The implicit receiver has a distinct object identity. |
| Exported routines | `floor(S/32) = 128` suffices for ordinary and protected spec/completion pairs together. Each protected procedure alone costs at least 12 bytes for `procedure R;` and 32 for a call-free completion `procedure R is begin null;end R;`. A protected function pair is longer. Thus `floor(S/44) = 93` also bounds just the protected operations. |
| All author routines | `floor(S/29) = 141` together, including ordinary Main-local procedures with a two-byte call body. Exclude the enclosing Main, package and singleton from this count. There are at most 144 author ownership identities across the program and 16 fixed runtime identities in the existing native auditor. |
| Direct call edges | At most `floor(S/2) = 2048` distinct written edges, including nested ordinary actuals. Reserve each callee identifier's first byte and the next byte. A second identifier cannot start at that next byte. The current composition has at most one simultaneously held application lock. |

For package, object and one protected operation name of byte lengths `P`,
`O` and `N`, respectively, `5P + 4O + 3N + 128 <= S`. Count the package
opening/closing names in spec/body and Main's with-name, the four singleton
opening/closing names and the operation's declaration, completion and end name.
At distinct positions the three mandatory pragmas contain at least 63 token
bytes, the two package headers/ends contribute 28 non-name keyword bytes,
and the singleton headers/private/ends contribute 39. Reserving 128 of
these 130 bytes leaves all name, state and call reservations available.
Consequently `P <= 792`, `O <= 990`, and `N <= 1319` independently. A
qualified `P.O.N` fits one `S`-byte comparison. Original name spans and
declaration identities avoid a separate identifier-length admission limit.
An ordinary routine can share a spelling with a protected operation. Preserve
both owners, their source coordinates and their respective declaration order.
[Native package pools](../src/silver_package_bindings.ads) · [Current scope adapter](../src/silver_application_report_metadata.ads)

Those inequalities bound report text. Filesystem components also have an
independent physical limit. The shipped PR #482 driver used the author package stem
for its caller-selected siblings and for the generated indexed report. With
`NAME_MAX = 255` on the Linux validation filesystem, a 248-byte stem makes
252-byte `.ads` and `.adb` components but a 256-byte `~1.spark` component.
The #514 repair uses the lowercase package name as the private physical stem
through 64 ASCII bytes, inclusive, and `pkg_unit` above that length. The
physical stem is therefore at most `P` bytes and fits each package file or
trace prefix charge below. Author sibling filenames and logical entity
qualifiers use the full name. The per-entity Why model filename has its own
64-byte producer bound.
[Filename ledger and reproducer](evidence/package-artifact-names-20261211/README.md)
· [Driver](../src/silver.adb) · [Per-entity and per-unit filename constructors][why-filenames]

## Producer and audit

The protected project selects the same application snapshots and Silver library
sources for GNATprove and GPRbuild. It sets `Builder.Global_Configuration_Pragmas`
to the compiler-owned file containing these pragmas.

```ada
pragma Profile (Jorvik);
pragma Restrictions (Max_Entry_Queue_Length => 1);
pragma Restrictions (Max_Protected_Entries => 1);
pragma Restrictions (Simple_Barriers);
pragma Restrictions (No_Implicit_Heap_Allocations);
pragma Restrictions (No_Relative_Delay);
pragma Restrictions (No_Dependence => Ada.Calendar);
pragma Restrictions (No_Dependence => Ada.Synchronous_Barriers);
pragma Partition_Elaboration_Policy (Sequential);
```

The [driver](../src/silver.adb) writes 426 bytes with an LF after each
line. The 4,096-byte comparison buffer covers this file.
The [Lean rendering](../proof/Silver/ProtectedToolProject.lean) uses the
same text. The [profile review](evidence/protected-entries-570-20261216/repair584/profile-review.md)
compares the restrictions with Ada 2022 D.13. The qualified GNAT entry
path depends on this complete configuration.

The package route uses the production Image adapter, explicit indexed unit
naming and `-U --mode=all --report=all --warnings=continue --checks-as-errors=on
--level=2 --prover=cvc5,z3,altergo --steps=100000 --timeout=0 --memlimit=1000
-j1 --no-loop-unrolling --no-inlining`. The project specifies
`-gnat2022 -gnata -gnato`, and the native build adds `-gnatdM`. The binder
consumes the compiled ALIs. The driver compares the ADC bytes and the three
author snapshots at the proof and build checks. Both tools receive the same
generated project path and rely on the project bytes remaining stable.
The #421 baseline supplies the observed binder flags, default runtime and
original raw `.spark` files. Its successful application had a task, used a
different proof command and produced unindexed filenames. The #508 probes
exercise the production indexed names and selected runtime closure.
[Driver](../src/silver.adb) · [#421 packet](evidence/ravenscar-feasibility-421-20261122/README.md) · [#508 packet](evidence/protected-objects-508-20261211)

| Evidence | Source-bound expectation for the new forms |
| --- | --- |
| `entities`, `spark`, `assumptions` | The package report owns the package, singleton, every protected procedure/function and every ordinary package body, including unused ones. Match the defining name and location in the original spec. Main owns Main and its local subprograms. It may reference retained callees at their package-spec origins. Each owned identity has exactly one complete `all` entry. A reference has no right to supply that owner's coverage, checks or claim. Resolve padded numeric IDs in their own report. The singleton can have an empty-dependency AoRTE claim and zero dynamic checks. Claims/dependencies of ordinary and protected routines follow their actual producer kinds and direct edges. |
| Protected component initialization | The protected type's VC generator visits each private component's explicit initializer. Accept successful applicable scalar checks under the singleton owner at the physical spec location. Static literals and checks discharged by the frontend can leave an empty list. The source initialization and elaboration proof still covers every cell. |
| Protected block and caller obligations | Existing `VC_RANGE_CHECK`, `VC_OVERFLOW_CHECK` and `VC_DIVISION_CHECK` may be applicable at scalar operations under their correct owners, together with existing checks in callers. The counter actually emits `VC_RANGE_CHECK` for its guarded update. Require the declaration-owner `SUBPROGRAM_TERMINATION` flow success for each getter and `UNINITIALIZED` initialization success for each required explicit `out` formal, including those of wrappers. Use exact eligible owner, formal and original location. `in out` and implicit self are distinct cases. |
| Ceiling | A retained reachable acquisition requires a Main-owned `VC_CEILING_PRIORITY_PROTOCOL` at the original Main declaration, with the proved message naming the selected package/object. The counter and mailbox each produce one, including wrapper calls. A getter can itself cause this obligation. A call-free protected action has an empty set of target locks. |
| Blocking and sharing | The producer checks vertices of protected actions for potential blocking and external reentry. Successful absence of these paths needs no positive nonblocking message. A high `POTENTIALLY_BLOCKING_IN_PROTECTED`, `CONCURRENT_ACCESS`, unexpected task/entry entity or `VC_TASK_TERMINATION` rejects a #417 report. The #421 two-entry-caller run returned zero with unresolved `CONCURRENT_ACCESS` in `flow`. |

For Main and the package on the protected route, the [producer][claims]
accumulates a set of assumptions for each claim. A retained callee contributes
one Effects token to an Effects claim. For an absence-of-run-time-errors
claim it contributes Effects and AoRTE, plus Post exactly for the runtime
operations `Put`, `Put_Line` and `First_Or_Default`. Those operations have
postconditions in the selected runtime. A package procedure named `Put`
keeps its own identity. Both readers reject duplicate tokens, incomplete
groups and references to the current unit root or singleton as callees.
The same token can occur in different claims. Repeated calls can contribute
one group and elimination can remove a whole group. The audit checks the
groups present in each claim. It relies on genuine generation for which
calls survive. [Independent review](evidence/protected-objects-508-20261211/integration-review/pairs-rereview-513.md)

The pinned generator recognizes a main-like routine only when it is a
parameterless compilation-unit procedure or integer-returning function.
It registers external function and procedure locks, closes the ordinary
call graph (including relevant elaboration), and takes a **set of target
objects** before emitting `Check_Ceiling_Protocol`. The protected actions
and selected author elaboration have no calls into the singleton. Hence
all ordinary wrapper paths from Main produce at most one such record.
The successful JSON carries the object subject. The detailed call chain
belongs to the failed-check branch. The default comparison on the pinned
target is `System.Default_Priority <= System.Priority'Last` (48 ≤ 97).
The safety argument in this fragment uses the ordinary runtime lock and the
absence of nested acquisitions. The #421 Linux observations report
`SCHED_OTHER` and no kernel priority-ceiling enforcement.
[Main recognition][main-like] · [Function locks][function-locks] · [Procedure locks][procedure-locks] · [Target set and wrapper closure][reachable-locks] · [Check construction][ceiling-check] · [Proved and failed messages][result-schema]

The protected audit derives the required ceiling set independently of the
`proof` array. It compares the phase-one and final ALIs and checks the
Why work order against Main's reachable singleton set. The
[producer identifies the original sites](trusted-boundary.md#library-level-protected-object-boundary)
of retained `EK_DIRECT_CALLS` and `EK_LOCKING_CALL` observations. Silver
derives the caller masks from the source reading. The controls cover getter-only calls,
procedure wrappers, unused operations and statically eliminated calls. Unit
and owner coverage is required even for an empty set. The report policy
requires matching target, owner and source, unique identities, full progress
and dependency coverage, and successful unsuppressed proof and flow records.
It checks `proof`, `flow`, `warn_error` and stop reason. Required witness
records use the success fields of the pinned schema, including
`severity = info` and the appropriate `how_proved`. Even a successful
ceiling record has `unproved_status.status = "unknown"` in these reports.
[Raw Main](evidence/ravenscar-feasibility-421-20261122/cases/baseline-v2/proof/initial/main.spark) · [Phase-one example](evidence/ravenscar-feasibility-421-20261122/cases/baseline-v2/proof/initial/phase1/main.ali) · [Negative flow control](evidence/ravenscar-feasibility-421-20261122/README.md#report-entities-and-checks)

For variable arithmetic/check sites the semantic source schemas, static
eliminations and producer splits determine the applicable obligations.
The audit relies on faithful and complete GNATprove generation. Delivery
requires Lean coverage for every admitted source schema and a successful
result for every emitted obligation. The independent #511 audit compares
per-unit reports, SARIF and summaries from the same run, with controls for
owner coverage, getter termination, `out` formal initialization and the
required ceiling witness. Removing a numeric check from one artifact
causes a mismatch with the other evidence. These comparisons rely on the
producer's complete obligation set.
[Existing assurance boundary](assurance.md#automatic-completion-and-the-external-boundary) · [Native audit](../src/silver_library_reports.adb) · [Protected controls](../tests/test_protected_reports.py)

## Per-report calculation

Use the reviewed #445 formula as the starting point, including the earlier
63-operator, ordinary root/argument/conversion, output, hidden ordinary
state, warnings, filename and dependency allowances. Those ordinary
site charges still apply in the new scopes. Explicit formals, leaf
operation bodies and call-bearing ordinary actuals all consume original
bytes. The bounded private-field selector uses a direct read or an update of
the receiver at one field. Each external protected call has one implicit
receiver, and only procedures get its output vertex. Flow's
`Get_Components` exposes just the whole object outside a protected action.
An ordinary wrapper can therefore have at most one additional inferred
global output for the singleton, irrespective of the number of private
components. Inside an action, ordinary package state and runtime output are
inaccessible. [Previous formula](../tests/test_capacity.py) · [Receiver construction][receiver] · [Component visibility][component-visibility] · [Field updates][field-update]

Let `K` count ordinary package states potentially written and `C` count
procedure call statements. The disjoint charge becomes

```text
128 + 5P + 4O + 9K + 2C <= S.
```

As before, each ordinary state in `K` has a declaration of at least seven
bytes plus two bytes for a direct assignment or writable actual. Each call
reserves one callee identifier byte and its statement semicolon. The other
128 bytes and repeated package/object names were reserved above. Retain the
five possible external targets and charge **two** extra receiver records
per call, covering the direct receiver and an ordinary wrapper's aggregate
output conservatively. The registered whole output vertex produces at most
one ineffective write diagnostic. The established schema is 526 fixed
bytes before the qualified-name dots and indexed trace markers, all within
768. Each record may also repeat the package prefix in its file and trace.
[Ordinary state and names](bounded-library-packages-report-capacity.md#new-multiplicity-implicit-state-outputs) · [Inferred output vertices][global-vertex] · [Ineffective-write branches][ineffective]

For this term, minimizing `O` at one only increases the available count.
Integer enumeration for `P >= 1`, `K >= 0` with nonnegative remaining space
gives

```text
max (K + 7) * floor((4096 - 128 - 5P - 4 - 9K) / 2) * (768 + 2P)
  = 173,107,880 at P=13, K=213 and C=991.
```

This replaces the previous 183,254,400-byte hidden-output schema term only
for a bundle containing the mandated protected shell. The old target/callee
name allowances remain in the calculation. Ordinary hidden and runtime
targets can arise through ordinary callees. A protected operation has no
such writes. For each of the two additional receiver records allow both a
qualified target and a qualified callee, or `2(P+O)` prefix bytes plus the
call's final identifier length. These final identifiers total at most `S`
across their written sites. Since `4(P+O)+2C <= S`,
`(P+O)C <= floor(S²/32)`. Dots fit the fixed schema.

For the remaining entries, let `A` be the protected operation count, `D`
the protected component count and `R` the combined author routine count.
For nonnegative counts with `ax+by <= S`, use
`xy <= floor(S²/(4ab))`. This bounds `OA` using `4O + 32A <= S` and
`PD` using `5P + 7D <= S`.

| Per retained application report | Bytes |
| --- | ---: |
| #445 per-report bound | 264,041,915 |
| Replace the ordinary hidden schema by the protected-shell maximum | −10,146,520 |
| Extra receiver target/callee names, `4 floor(S²/32) + 2S` | 2,105,344 |
| Additional object qualifier in routine metadata, `40(floor(S²/(4·4·32)) + floor(S/32))` | 1,315,840 |
| Singleton entity, coverage, claim and timing block, `65536 + 4S` | 81,920 |
| One Main ceiling schema, `2048 + S` | 6,144 |
| Additional initialization roots, `2048 floor(S/7) + 2 floor(S²/(4·5·7))` | 1,437,754 |
| Additional signed-initializer sites, `63(2048 + 2 floor(S/5))` | 232,218 |
| Receiver-specific flow allowance, `4(floor(S/29)+3)(1024 + 2 floor(S/5) + 2S)` | 6,251,904 |
| **Protected report envelope** | **265,326,519** |
| **Remaining in 256 MiB** | **3,108,937** |

The following producer details justify the additional terms.

* The object qualifier adds `O+1` bytes to an operation's entity name.
  Numeric IDs carry ownership, dependencies and timings. Giving each operation
  40 such prefixes preserves the earlier metadata allowance. The singleton
  itself adds one block with one source location, one AoRTE claim and at most
  the existing per-scope timing-key allowance. Four full name lengths cover
  its source name and filename fields. No source instantiations, author
  postconditions or task scopes occur. [Claim registration][claims] · [Fixed metadata ledger](report-capacity.md#retained-data-envelope)
* The successful ceiling record has the standard proof fields and one
  package/object subject. Using the existing maximal-width statistics and
  position serializer, `VC_CEILING_PRIORITY_PROTOCOL` and the message
  `ceiling priority protocol is respected for "."` take **1,360 bytes** with
  Main filenames. The remaining `P+O` bytes fit `S`. Counterexample text or
  a call trace attached to a failing result cannot establish successful
  evidence. [Schema fixture](../tests/test_capacity.py) · [Result construction][result-schema]
* The protected type generator checks one explicit scalar initializer per
  field. The ordinary object default checker skips protected field traversal,
  and translating a component declaration as a declaration emits no second
  body. For literal Boolean/Integer initializers with an optional Integer
  sign, allow again one root per cell and one overflow site per sign. Each
  charge includes the possible package file/check-file occurrences. Component
  constraints are static, and discriminants, predicates, interrupt handlers
  and user type invariants are excluded by the selected grammar. Ordinary
  arithmetic and direct assignments in operation bodies retain their
  original physical site charges. [Protected type generator][protected-init] · [Default checker][default-init] · [Declaration traversal][component-decl]
* Flow groups field vertices by `Entire_Variable` when collecting unused
  variables/initial values, handles concurrent self specially for
  `INOUT_ONLY_READ` and uses a set for positive initialization. Outside
  the action the singleton has one representation. Allow one each of
  unused-variable, unused-initial-value, unwritten-export and positive
  initialization records for the receiver per scope, even on routes
  that suppress them. Each allowance includes two file/trace prefixes and
  two full `S`-byte name payloads. A successful report can use only an
  exact independently recognized diagnostic. This storage charge grants
  no new warning acceptance. Body statement warnings and explicit formals
  are already in the ordinary ledger. [Whole-object grouping][whole-flow] · [Unwritten concurrent exports][unwritten] · [Initialization messages][init-flow]

The application driver reuses the 268,435,456-byte library-level
`Silver_Report_Storage.Bytes` buffer for the package and Main.
`Silver_Libraries.Check_Proof_Evidence` reuses a separate 262,144-byte local
`Report` buffer for the four fixed runtime reports. Those units contain no
protected declaration or call into an application unit. Counting two
application bounds and four runtime limits gives **531,701,614 projected
bytes** for the six reports in aggregate.
[Application driver](../src/silver.adb) · [Runtime reader](../src/silver_libraries.adb)

The projection consumes complete original JSON and replaces only immediate
`check_tree` values of top-level flow/proof records. Raw files, solver context,
time, deployment stack and process memory require their own evidence. The
separate null-program route retains its existing domain.
[Reader and projection](report-capacity.md) · [Library report limits](../src/silver_library_reports.ads)

The #511 capacity regressions implement the serializer and the independent
integer maximum. The dense bundle test exercises the combined 4,096/4,097-byte
boundary, long qualified names, equal operation spellings in different
owners, dense private components, repeated calls and an unused getter. The
calculation covers projected report storage. The feature record links the
assurance for the raw and projected report policies and the operation proof
on the original source.
[Capacity regressions](../tests/test_capacity.py) ·
[Delivery assurance and validation](protected-objects.md#delivery-assurance-and-validation)

[why-filenames]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L316-L357
[main-like]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/spark/spark_util-subprograms.adb#L1851-L1884
[function-locks]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_utility.adb#L366-L383
[procedure-locks]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-control_flow_graph.adb#L6356-L6379
[reachable-locks]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_generated_globals-phase_2.adb#L3196-L3275
[ceiling-check]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L741-L862
[result-schema]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_error_messages.adb#L835-L996
[receiver]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-control_flow_graph.adb#L7089-L7141
[component-visibility]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_utility.adb#L1116-L1167
[field-update]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-expr.adb#L12362-L12391
[global-vertex]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-control_flow_graph.adb#L6863-L6948
[ineffective]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L1843-L1985
[claims]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-assumptions.adb#L116-L190
[protected-init]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L4378-L4429
[default-init]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-expr.adb#L5245-L5275
[component-decl]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-expr.adb#L23148-L23159
[whole-flow]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L1188-L1268
[unwritten]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L945-L1029
[init-flow]: https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L3215-L3396
