# Library-level protected scalar objects

## Status and scope

The finite package form on Linux x86-64 supports one library-level protected
object of an anonymous type. The environment task is its sole caller.
#508 defined the admitted forms. #509 implemented declarations,
initialization and profile selection.
#510 implemented operations and callers with their proofs. #511 covers the
composed delivery, including the #514 package filename repair and the #515
Rosetta Singleton mapping.
[PR #513](https://github.com/berkeleynerd/silver/pull/513) ·
[Oracle](../oracle.md) · [Language rules](../language.md#library-level-protected-scalar-object) ·
[Capability plan](ravenscar-tasking-plan.md#protected-object-delivery) ·
[Delivery assurance and validation](#delivery-assurance-and-validation)

## Source and elaboration

A protected application has the existing three author files, the selected
library package specification, matching body and Main. Main selects the package
through its existing context clause. Each file has its usual Silver
`pragma SPARK_Mode (On);` just inside the declarative part. All three together
share the 4,096-byte source and 63 arithmetic/concatenation operator limits.
Token boundaries, identifiers, ASCII case folding, per-expression operand limits
and file-local comment termination follow the current language. Single-file and
ordinary package programs select their existing admission and tool policies.

The protected package form has the following order. Each repetition consumes
original source in its own unit. `N` and `P` stand for author identifiers. Each
closing identifier must match its opening declaration.

```text
specification
  package P is
    spark_pragma
    { existing exported scalar constant or Integer subtype }
    protected N is
      one or more operation signatures
    private
      one or more initialized scalar components
    end N;
    { ordinary package routine signature }
  end P;

body
  { existing package-body runtime context clause }
  package body P is
    spark_pragma
    protected body N is
      one completion per protected signature, in declaration order
    end N;
    { existing initialized ordinary package-body state }
    { completion per ordinary signature, in declaration order }
  end P;
```

The declaration creates one object of an anonymous protected type at library
level. Its protected operations require completion, so a package that contains
only this object qualifies for its package body. This fragment has one selected
package and one protected singleton. Named protected types, additional instances,
objects local to Main, discriminants, entries, interrupt handlers, task units,
aspects, object renamings and executable package elaboration statements are
outside this finite grammar. See [static tasks](static-tasks.md) and
[protected entries](protected-entries.md) for the persistent alternatives.
[Ada RM 9.4](../references/ada/2022/RM-9-4.html)

Each private component declaration has a single identifier, a scalar mark, an
optional Integer range constraint, an explicit `:=`, and an initial value.
Marks are the visible predefined `Integer`, `Boolean`, or an earlier exported
named Integer subtype. The optional nonempty static range must lie inside the
mark and follows the existing static bound-expression rules over visible
static package constants, literals and admitted operators. For Integer initialization the value is one
existing scalar integer literal with an optional directly applied sign, under the
existing sign, literal-domain and budget rules. For Boolean initialization it is
the visible predefined literal `True` or `False`. Check the value against the
declared component domain. These literal initializers make each component's
initial value independent of component evaluation order and of any call. Mutable
state in the ordinary package body retains its existing initializer rules and
cannot use protected calls. The object and all its cells exist at specification
elaboration. The matching protected body makes its operations callable before
Main executes. Main, rather than a package elaborator or initializer, initiates
the chain of external protected calls in this increment.
[Ada RM 9.4(12–15)](../references/ada/2022/RM-9-4.html#p12)

The protected public part declares procedures and functions using the scalar
package signatures. Procedure parameters have explicit `in`, `out`, or `in out`
modes. Function parameters have explicit `in` mode and the result has a scalar
mark. Zero-parameter operations omit the parentheses. Each formal has one name
and the complete signature has unique formal names. Types, modes, names,
parameter order, result subtype identity and subprogram kind must match between
specification and body. Named Integer subtypes with equal bounds retain their
distinct declaration identities. Inline formal constraints, arrays, defaults,
overloading, expression-function completions and private operations are outside
the new operation grammar. Ordinary routines retain their existing forms.

Normal package visibility applies to the singleton and ordinary exports. The
protected operations and components occupy the object's own declarative region.
Each member name differs from all other members, the singleton and the
package. A member can hide an earlier exported scalar constant or subtype.
A formal or local can hide a member but cannot repeat the package name.
Ordinary body state can reuse a component name. The singleton name is
fresh in the package. The [language rules](../language.md#library-level-protected-scalar-object)
also govern declaration order and type visibility.
An ordinary routine and a protected operation may have the same spelling in their
different scopes. Resolve every use with its actual scope, declaration order and
nearest applicable binding, including formal, local and loop-binder hiding. A
hidden identifier cannot be recovered by skipping its hiding declaration.
Inside an operation, a bare visible component name denotes the current object's
cell. Only operation bodies have this access. There is no client selection of
a component, access value, copied object or alias of a cell.

## Operations and callers

A protected operation has a block body. Its locals use existing initialized
Integer/Boolean scalar declarations, with call-free initializers evaluated in
source order on each invocation. The scalar expression, Boolean condition and
guard-refinement rules apply to visible component values, formal values, earlier
locals and earlier public scalar constants as appropriate to the point of use.
An operation's local initializers cannot read an `out` formal. The domain at entry is the product of the **full declared domains** of all
components and readable formals, including for unused operations. Component
initializers and particular Main values supply no narrower entry facts. Integer
arithmetic, division, comparisons, assignment, and subtype/result checks use the
existing bounds and executable guard rules. Boolean operators retain their Ada
evaluation and short-circuit meaning.

The protected statement grammar consists of null statements, assignments to
visible writable bare scalars, and the existing scalar `if`/`elsif`/`else` forms
recursively over those statements. Protected procedures have the existing leading
sequence of one assignment per `out` formal in declaration order. Each right-hand
side uses the pre-output frame with all `out` formals unavailable. After the
prefix, writable formals begin the ordinary body analysis at their full declared
domains. An operation may read its initialized locals, readable formals and its
own cells. A procedure may update its mutable locals, writable formals and own
cells. A function may update its mutable locals. It ends in a single outer
`return` of an expression fitting the declared result. Every branch sequence and
body satisfies Ada's nonempty statement-list requirement, counting the terminal
return or output-prefix assignment as a statement.

The protected grammar excludes calls to subprograms, including other operations
of the same object, ordinary helpers and runtime operations, in **every**
expression, declaration, condition, output prefix, return and statement.
Predefined scalar operators keep their existing meanings. Protected bodies have
no counted or indefinite loops, entries, delays or nested declarations of
subprograms. Finite assignment and conditional statements suffice for bounded
updates of arbitrary private scalar cells and multiple correlated outputs. A
function's private read is consistent throughout the action. Every procedure
finishes its writes to all affected cells within one action.
[Ada RM 9.5.1](../references/ada/2022/RM-9-5-1.html) ·
[SPARK tasking verification rules](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst)

| Calling context | New external call forms |
| --- | --- |
| Main's executable statements, including branch and loop bodies | `P.N.Op` using the selected package, singleton and public operation |
| Ordinary package procedure's executable statements, including branch and loop bodies | `N.Op` using the visible singleton. Only a whole-assignment getter is available during the output prefix. After the prefix a wrapper may also invoke protected procedures and earlier ordinary procedures. Main can call the wrapper through `P.Wrapper`. |
| Ordinary functions, closed Main-local functions/procedures, object or local declarations, and protected operation bodies | The source grammar for these contexts excludes protected calls. An ordinary function cannot acquire the object through a helper. |

A protected procedure call is a standalone statement. A protected function
call may occur only as the complete right-hand side of an assignment to a
writable **bare ordinary scalar** in an eligible caller. The result kind and full
declared result interval must fit the target. A parenthesized call, a protected
read in an initializer, an arithmetic operand, comparison, guard, nested actual,
Image, array component assignment or return is outside the admitted protected
call forms. SPARK treats a protected function as volatile and restricts its
external use to non-interfering contexts. Whole-scalar assignment supplies
one such context with an explicit snapshot and a stable destination. Subsequent
arithmetic, guards and existing I/O may use the captured caller value.
[SPARK RM, external state and non-interfering contexts](../references/spark/16.1/docs/lrm/source/packages.rst)

In the ordered `out` prefix of an ordinary package procedure,
`Result := N.Getter;` may initialize the required output directly. The getter
must be the complete right-hand side and its result must fit the formal. Each
prefix RHS has the same pre-output visibility and ordinary scalar facts. Its
actuals cannot read any `out` formal or use a runtime effect. Each getter
takes its own snapshot of the protected store at its own source position. A
prefix with two such assignments does not acquire a common protected snapshot.
The [`OutputOrder` relation](../proof/Silver/ProtectedEnvironmentOutputs.lean)
uses one entry frame for these separate acquisitions because only the
environment task runs, getters preserve the protected store and prefix
assignments write only to locals. [Concurrent callers](ravenscar-tasking-plan.md#getter-observations-across-task-switches)
will need a proof about the state at each acquisition.
The protected procedure's own prefix executes inside its action and is call-free.

The complete actual list uses the existing positional and named association
rules. Typed scalar `in` expressions must be safe in the caller's incoming state.
Ordinary pure calls allowed there retain their ordinary call and alias rules.
Volatile protected calls cannot be nested in actuals. Writable actuals are
visible mutable bare ordinary scalar locations of the right kind. Check
copy-in range containment for `in` and `in out`, complete declared result
containment for copy-back to every writable location, and the existing
nonaliasing rules for all actual reads and writes. Reordering selectors cannot
change their formal identities. Actual evaluation precedes execution of the
protected body. Copy-back and assignment of a returned value refer to the original
caller's ordinary locations. A matching result interval is the only Integer
fact supplied for a fresh result. Boolean results supply no predicate about a
later call. [Ada RM 9.5.1(3)](../references/ada/2022/RM-9-5-1.html#p3) ·
[Silver scalar associations](../language.md#named-scalar-argument-associations)

Ordinary package-state reads, writes and sequential runtime effects remain
subject to the ordinary package and Main rules and physical unit contexts.
Outside an action an ordinary package procedure may call a protected operation,
then call another wrapper or perform permitted I/O. All those actions occur on
the environment task. Ordinary routines cannot see private protected cells.
Inside an action there is no syntactic route to ordinary mutable package state,
I/O, input acquisition, validity queries, a wrapper or another acquisition.
A call spelled in dead code or an empty ordinary loop still undergoes source
resolution and the relevant call/effect checks.

## Interleavings, ceilings and the host

The application has one environment task and zero author tasks, entry queues
or interrupt handlers. Model actual execution with the concrete ordered scalar
store. For every permitted operation and every store in the product of component
domains, prove initialized outputs, in-range result and successor cells,
preservation of all cells outside its possible writes, and the ordinary caller
frame and I/O trace across the operation. A function preserves the entire shared
store. A fresh call may use either kind of operation regardless of prior calls.
Induction on arbitrary serial selections of permitted actions gives the same
invariant for every finite history. Ada permits readers to overlap and requires
writers to exclude both readers and other writers. In this fragment the sole
environment task issues one call at a time. Scalar input snapshots, result
values and copy-back to ordinary caller locations follow Ada call boundaries.

Separate calls may observe different cell values. The analysis never imports a
caller guard on a previous result into a new action. For example, an in-range
`Old` can justify `Old + 1` under a suitable guard. A second `New_Value :=
P.N.Read;` has the full result domain and needs its own guard. A wrapper calling
two getters gives two snapshots. A single procedure can return a coherent pair
through distinct `out` actuals. For each environment input the program execution
theorem supplies an ordered trace. It applies the history argument at each
acquisition in that trace. The acquisition records the caller. Future task activation and scheduling
need their own source and progress arguments.
[Environment execution proof](../proof/Silver/ProtectedEnvironmentSafety.lean)

All calls from Main reach a protected action with no action held. All protected
procedures and functions are call-free. Consequently the held-application-lock
depth along every source call path is at most one, and acquiring another lock
while holding it is unreachable. No permitted action contains a potentially
blocking Ada operation. With one caller there is no contention for the object.
A future concurrent caller could have to wait before entering an action.
A schedule-independent waiting bound would require additional assumptions.

Author source specifies no priority, interrupt, scheduler, CPU or dynamic
priority-setting operation. Ada gives the environment task the default base
priority and the singleton the ordinary maximum ceiling. Ordinary wrappers
execute at their caller's priority and acquire no other lock on the way to the
call. Thus every possible acquiring caller satisfies
`System.Default_Priority <= System.Priority'Last` (48 ≤ 97 on the pinned Linux
target). For an unused operation with no potential caller the quantified
caller condition is vacuous.
SPARK computes potential direct and indirect callers. The resulting applicable
ceiling condition is owned by the caller identified by the producer.
[Ada RM D.1(19)](../references/ada/2022/RM-D-1.html#p19) ·
[Ada RM D.3(9–13)](../references/ada/2022/RM-D-3.html#p9)

The #421 tasking experiment used the default full GNAT runtime on
unprivileged Linux. Its binder selected ceiling locking, FIFO dispatching,
sequential elaboration and blocking detection. In the
[#508 programs without tasks](evidence/protected-objects-508-20261211/README.md),
the binder records ceiling locking, FIFO dispatching and blocking detection.
It omits the task activation policy assignment. The configuration and ALIs
retain the sequential elaboration selection. The observed kernel threads used `SCHED_OTHER`. The runtime
omitted priority-protect mutex attributes on this host. The data-safety
argument needs the trusted runtime's ordinary mutual exclusion between a writer
and every other caller, visibility of its completed updates, scalar parameter
semantics and library elaboration. The admitted source and static priority
inequality establish the call/lock properties above without needing a kernel
priority boost or a particular dispatch order. The scope covers safety and
ordinary finite sequential program execution under the existing resource/runtime
premises. Fairness, FIFO enforcement, hard deadlines and timing bounds are
outside #417. [Retained runtime and configuration evidence](evidence/ravenscar-feasibility-421-20261122/README.md#runtime-observations-and-environmental-qualification)

## Counter and mailbox

These two programs use separate application packages. Each begins with its own
freshly elaborated object. The counter saturates at two. Its wrapper takes the
lock once per `Step`. The Main call after the wrapper exercises saturation and
the observed result is two.

[metering.ads](../samples/protected_counter/metering.ads) · [metering.adb](../samples/protected_counter/metering.adb) · [main.adb](../samples/protected_counter/main.adb)

The mailbox offers one full-domain Integer slot. An offer to an occupied
mailbox leaves the first value intact and reports `False`. A take returns the
previous occupancy and either the stored value or zero for an empty mailbox.
Both outputs describe the same protected action. A separate `Occupied` getter
captures the occupancy at its own call.

[channel.ads](../samples/protected_mailbox/channel.ads) · [channel.adb](../samples/protected_mailbox/channel.adb) · [main.adb](../samples/protected_mailbox/main.adb)

The mailbox driver prints ` 17` then ` 0` with a line feed after each on the
successful-output path. The occupied offer, full take, getter, and empty take each
have their own action. Existing I/O contracts govern external failures. The
#508 producer packet exercises separate original-unit counter and mailbox
controls with the indexed GPR naming, selected runtime and compiler-owned
configuration. Its outcomes characterize the native producer on those inputs.
[Producer evidence](evidence/protected-objects-508-20261211/README.md)

## Source-derived membership, execution and proof

| Integration point | Required correspondence on the delivering inputs |
| --- | --- |
| Whole application | `Silver_Application_Units.Bundle` supplies distinct physical spans for the original spec, body and Main. Extend the actual `Silver_Output_Profile.Analyze_Application` path from `Package_Spec_At` through `Package_Body_At` and `Package_Main_At`. The accepted branch must agree with the grammar, including source exhaustion, for arbitrary valid or invalid input. The ordinary branch must account for source containing `protected` in trivia or ordinary identifiers. [Native admission](../src/silver_output_profile.adb) |
| Specification and body | Derive object identity, the private boundary, declaration/type/initializer spans, each signature and its original completion from the unit slices. Retain body and spec name occurrences, full formal slices including the zero case, and the membership of every operation and cell in its actual owner. Connect each typed cell to its evaluated initial value and declared domain. Ordinary body-private state has a different declaration site and owner. [Native package bindings](../src/silver_package_bindings.ads) |
| Statements and calls | The physical readers must resolve every component, qualifier, formal association, return, assignment and wrapper edge. Accumulate direct reads/writes from those uses, including conditions, local initialization, output prefixes and syntactically present branches. Compute potential acquisitions, state reads/writes, outputs, I/O and blocking effects in ordinary completion order through the existing call graph. Preserve the distinction between the source read of a component and the synchronized object as a report/global identity. Enforce the separate body, runtime-context and alias restrictions at every source entry point. |
| Actual semantics | Derive the initialized store by elaborating this source. Derive each operation transfer from its own body on every admissible incoming store and input tuple. Update the actual store and actual caller locations in source order, with the stipulated copy-in, lock, completion, copy-back and result semantics. Every placement inside Main or a wrapper must use that transfer, including repeated calls along branches and loops. Preserve the existing output prefix/failure semantics and complete ordinary scalar/frame behavior. |
| Configuration and binary | Select the protected tool route from the accepted object's specification span. Keep the same byte-for-byte author units and selected runtime units throughout proof and build. Write the [exact compiler-owned configuration](protected-objects-report-capacity.md#producer-and-audit) with Jorvik, seven explicit restrictions and Sequential elaboration. This preserves the Ravenscar requirements. The same GPR `Builder.Global_Configuration_Pragmas` and source closure must feed GNATprove and compilation. Bind the corresponding ALIs. Use the same project path under the [stable workspace premise](trusted-boundary.md#library-level-protected-object-boundary), recheck the configuration bytes at both tool boundaries and retain the proof/build flags, ALI restrictions, sequential elaboration selection, binder locking and dispatch policies (`C` and `F`) and blocking detection on the real protected route. [Actual driver](../src/silver.adb) · [Earlier proof/build/binder route](evidence/ravenscar-feasibility-421-20261122/README.md#configuration-and-exact-producer-route) |
| Complete proof | Use the original bundle and protected configuration throughout the pipeline. Establish decidable membership, correct acceptance and rejection, finite execution under the runtime premises, complete source-derived Bronze/Silver obligations and their automatic discharge, and preservation under the documented native and tool premises. Include unused operations and ordinary functions/procedures, globals, caller/lock/termination checks, range and flow checks. Construct the source interpretation from the physical readers, their complete helper contracts and actual callees. A premise declaring the whole parse, correct effects, initialized state, coverage or discharge of the requested result would leave that conclusion open. [Protected source endpoint](../proof/Silver/ProtectedCurrentSourceSafety.lean) · [Assurance and premises](assurance.md#library-level-protected-scalar-object) · [Delivery evidence](#delivery-assurance-and-validation) |

A memory-safe parser, a changed source hash, or a proof over an independently
supplied list of operations cannot provide the link between these rows. Tests
should independently vary a declaration's owner, initial Boolean, integer range,
operation body, qualification, wrapper chain and report owner while retaining the
surrounding shape. In particular, a mutation to a body write or getter must
change the source-derived effect or execution. The final source and tool
theorems must consume the same bundle, configuration and original declaration
identities as the driver.

## Acceptance, diagnostics and capacity

The normal `silver check` entry point decides application membership. An excluded
three-unit form receives the existing exit status 2 and application-catalogue
rejection before the proof tools run. A missing/unreadable selected unit or
an inability to maintain identical tool inputs uses the existing infrastructure
path. A failed proof or incomplete proof evidence for an admitted program is a
verification failure. [Compiler diagnostics](../README.md#use-the-compiler)

| Control | Property exercised |
| --- | --- |
| Lower/upper Integer endpoint, Boolean true and false, several differently named cells, unused operation, absent/extra body and zero/multiple formals | Correct elaboration, identity, signature and whole-unit coverage |
| Missing initializer, initializer outside a nonempty range, mismatched end name, wrong completion order, duplicate member, second singleton | Source-bound membership rejection |
| `P.N.Cell`, wrong singleton prefix, wrapper's direct component read, operation reading ordinary mutable state, function assigning its own component | Private scope, actual owner, read-only function and correct hiding |
| Naked getter in a guard, arithmetic on a fresh getter, guarded previous snapshot followed by an unguarded arithmetic step on another full-domain result | Volatile expression context, full declared entry/result domains and discarded relational facts |
| Unchecked `Value := Value + 1` in the bounded counter, repeated writable actual, read/write alias, write-back to too small an actual | Executable guards, arithmetic and scalar copy-back |
| Direct I/O, call to an earlier I/O wrapper from an action, nested call on the singleton, forbidden call in an unused body or dead arm | Transitive blocking/call coverage and maximum held-lock depth |
| Counter through wrapper and Main, failed second offer and empty take, distinct output actuals, ordinary runtime I/O following snapshots | Executable effects and separation of synchronization from sequential output |
| Missing configuration, wrong source/report owner, missing protected function or qualifying ceiling witness, unresolved flow/proof record with successful producer exit | Source/configuration identity and fail-closed report acceptance |

Let `S = 4096`. The three selected source spans and one singleton set an exact
maximum of three application units and one protected object. The single shared
package state pool needs at most `floor(S/7) = 585` cells, including ordinary
body-private state. Each cell has its own declaration span of at least seven
bytes even with a one-character named subtype. Explicit formal slots also fit
their shared `floor(S/7)` allowance. The ordinary and protected signature/body
pairs together fit the existing `floor(S/32) = 128` package-routine slots.
Each pair has its own declaration and body syntax of at least 32 disjoint
bytes. Within that pool, a protected signature costs at least 12 bytes and its
call-free completion at least 32 more, giving at most `floor(S/44) = 93`
protected operations even before paying for the surrounding declarations. All
Main-local and package subprogram bodies together fit the looser
`floor(S/29) = 141` body count. Keywords, formal declarations, close names and
an executable body are original syntax. Zero-formal calls allocate no formal
slots. Body/source bytes are not recharged as new cells or formals per call.
These are derived storage bounds, separate from the one-singleton language
restriction. [Existing body and formal accounting](procedure-runtime-effects-report-capacity.md#procedure-inventory)

Source-derived report ownership must include the package, singleton and every
protected and ordinary operation in the package report, plus Main and every
ordinary local routine in its report. Referenced operations may also appear in
another unit's entity table. Match unit, owner chain, operation and appropriate
spec/body source positions before accepting records. Require the producer's
applicable implicit function termination witnesses and caller ceiling checks.
The one potential environment-task caller can reach one distinct singleton
directly or transitively. Repeated calls through a wrapper do not create a
different caller-object pair. Account separately for static elimination and
unreachable producer edges using the pinned producer's actual generating rules.
Reject missing, unresolved, wrong-owner and unexpected evidence under the exact
applicable schemas, including high flow records when the tool exits zero. Preserve
the current whole-unit and selected-runtime audit. [Retained actual report inventory](evidence/ravenscar-feasibility-421-20261122/README.md#report-entities-and-checks)

The protected-form capacity calculation gives **265,326,519 projected bytes per
Main or package report**, leaving 3,108,937 bytes in the 268,435,456-byte
shared buffer. Two such reports and the four selected runtime domains give
531,701,614 projected bytes in aggregate, read sequentially. It charges the
mandatory package, protected and Main shells, qualified identities at their
repeated use sites, separate owners and locations, potential global writes
and receiver occurrences, initializer and operation records, termination and
the caller ceiling condition. These bounds concern the retained projection.
The raw proof tree, process stack, solver memory and elapsed time have separate
resource premises. The [capacity review](evidence/protected-objects-508-20261211/integration-review/capacity-review-513.md)
reproduced the bound under the documented producer assumptions.
[Protected-report derivation](protected-objects-report-capacity.md) ·
[Preceding package envelope](procedure-runtime-effects-report-capacity.md#successor-calculation)

## Review findings and repairs

The [independent reviews and controls](evidence/protected-objects-508-20261211/integration-review/)
cover the following repairs on [PR #513](https://github.com/berkeleynerd/silver/pull/513).
Each issue identifies the reviewed input, the corrective commits and the
applicable checks. The shared delivery decision belongs to
[#511](https://github.com/berkeleynerd/silver/issues/511).

| Finding | Disposition on the branch |
| --- | --- |
| [#514 Long package names](https://github.com/berkeleynerd/silver/issues/514) | Reproduced on the released compiler. Short physical filenames preserve the original author bytes and logical owners. The [248-byte and collision cases](evidence/package-artifact-names-20261211/) passed, including the later SARIF corrections. |
| [#516 Boolean literal visibility](https://github.com/berkeleynerd/silver/issues/516) | Four false admissions reproduced. The declaration reader checks the binding before installing the new cell. |
| [#517 Numeric owners](https://github.com/berkeleynerd/silver/issues/517) and [#518 Flow sites](https://github.com/berkeleynerd/silver/issues/518) | Both readers check protected body and initializer ownership and exact termination and output sites. The entire protected specification span is reserved, including private bounds. |
| [#519 Direct call rows](https://github.com/berkeleynerd/silver/issues/519) | Both readers reject outgoing calls from a protected action and check direct runtime calls against their owner. The [trusted boundary](trusted-boundary.md) explains the scope and order check on closed Main-local callees. |
| [#520 Obligation coverage](https://github.com/berkeleynerd/silver/issues/520) and [#521 File-derived receipt](https://github.com/berkeleynerd/silver/issues/521) | The source inventory, protected configuration, issued proof step and artifact share one job. The #521 proof derives the model reader results, source masks and spelling bounds from the selected inputs under the documented producer assumptions. |
| [#522 Acquisition order](https://github.com/berkeleynerd/silver/issues/522) and [#523 Completion](https://github.com/berkeleynerd/silver/issues/523) | Actual Main and wrapper execution supply the ordered acquisitions. The Boolean getter must have a visit. The public field uses the physical protected continuation and getter accumulator. |
| [#524 Tool versions](https://github.com/berkeleynerd/silver/issues/524) | The readers compare a common canonical FSF 16.1 patch across both units. The second patch was a synthetic control. |
| [#525 Unit roots](https://github.com/berkeleynerd/silver/issues/525) and [#526 Assumption sets](https://github.com/berkeleynerd/silver/issues/526) | The two report policies reject root targets, duplicate tokens and partial predicate sets per retained callee. The producer can eliminate a whole call. |
| [#527 Static Boolean stack](https://github.com/berkeleynerd/silver/issues/527) | The reader builds its large context only at the atom. The [Linux measurements](evidence/protected-objects-508-20261211/stack/) cover deep actions, wrappers and Boolean groups at the source limit. General stack capacity remains [#119](https://github.com/berkeleynerd/silver/issues/119). |
| [#528 Compiler diagnostics](https://github.com/berkeleynerd/silver/issues/528) | The compiler auditor recognizes the protected reader's genuine array-initialization and reassociation advisories under the existing metadata and SARIF checks. Each obligation still requires discharge. |
| [#529 Private declaration correspondence](https://github.com/berkeleynerd/silver/issues/529) | The [independent proof review](evidence/protected-objects-508-20261211/integration-review/integrated-proof-review-5cd946.md) verified the selected physical readers after hiding, the two declaration loops and the rejected final attempt. |
| [#530 Standalone report helpers](https://github.com/berkeleynerd/silver/issues/530) | [Independent review](evidence/protected-objects-508-20261211/integration-review/native-coverage-530.md) found four private procedures checked only in their callers. Explicit global contracts preserve their parameter domains and request separate analysis. |
| [#531 Solver cache budgets](https://github.com/berkeleynerd/silver/issues/531) | The [cache review](evidence/protected-objects-508-20261211/integration-review/cache-budget-531.md) identified reused failures from the lower budget. Normal compiler proofs now select their solver cache by proof options and toolchain lock. |

### Response to the December 14 review

[Review #532](https://github.com/berkeleynerd/silver/issues/532) examined
`e6743ccba0`. Its findings reopened the delivery decision. The earlier Linux
results below identify the inputs reviewed at that time. The
[renewed proof review and complete Lean check](evidence/protected-objects-508-20261211/integration-review/receipt-review-532.md)
cover the repaired implementation at `8ad2d8bbf8`. The
[complete Linux compiler audit](evidence/protected-objects-508-20261211/integration-review/native-full-532.md)
covers the matching native inputs. The
[report and language review](evidence/protected-objects-508-20261211/integration-review/controls-review-532.md)
checks the rejection controls, names and installation paths. The
[renewed delivery record](evidence/protected-objects-508-20261211/integration-review/delivery-review-532.md)
covers the full regression and the independent reviews.

| Finding | Decision and scope |
| --- | --- |
| M1 | Require a source-linked assessment before merge. [#534](https://github.com/berkeleynerd/silver/issues/534) and [#535](https://github.com/berkeleynerd/silver/issues/535) give the ALI and Why steps a shared rendering and interpretation. [#536](https://github.com/berkeleynerd/silver/issues/536) connects those steps, the final receipt and the Main report gate. The claim concerns supported producer files and the selected driver path. It excludes a general Ada interpreter and a classification of every damaged file. |
| L1 | The [assurance statement](assurance.md#library-level-protected-scalar-object) names the physical worker equations, native contracts, outer readers, storage, source interpretation and external tools. This delivery constructs no closed Lean witness to all of these premises. [#542](https://github.com/berkeleynerd/silver/issues/542) tracks an example with the physical workers instantiated. |
| L2 | Faithful generation is an external premise. An elimination has no Lean certificate. Structural tokens have no general mapping to GNATprove records. The source argument covers the full inventory independently. Termination follows from total execution functions. |
| L3 | The [producer boundary](trusted-boundary.md#library-level-protected-object-boundary) specifies layout, byte ranges, locking coverage, direct symbols, owner inventory and cross-channel agreement. The successful request projection uses workspace stability. The Main gate is conditional on the raw report response. Publication effects are external. |
| L4 | A source trace exists for each input. Each acquisition identifies a caller and gives a checked step on the incoming state. Ordinary assignments can intervene. Uniqueness is open in [#542](https://github.com/berkeleynerd/silver/issues/542). |
| L5 | Admission combines interpreted fragments, exact source pins and hand-paired meanings. A pin checks the selected text. Its interpretation still needs review against that text. |
| L6 | Current ordinary and protected installations use whole-scan equations. There is no equivalence theorem to the earlier per-callee walk or historical acceptance. The older packed source and native execution lemmas now take a physical library. |
| L7 | In the earlier full run CVC5 alone proved the assertion at `silver_output_profile.adb:10499:16` in 205.642 s and Alt-Ergo alone proved the postcondition at `4344:27` in 203.076 s (203.054 s in the raw attempt). The option was `--timeout=60`. Older measurements found a 241 CPU-second guard. That guard was not measured in this run. [#373](https://github.com/berkeleynerd/silver/issues/373) tracks headroom. |
| L8 | The previous complete Lean audit used incremental objects and a fresh axiom audit. It gives no clean-build or separate kernel-replay result. |
| L9 | The prior 984 methods comprised 815 retained and 169 refreshed results. An earlier 16 MiB stack overflow prompted the 64 MiB Linux validation setting. The new wrapper captures stack limits and executable hashes. [#541](https://github.com/berkeleynerd/silver/issues/541) tracks recording these in the managed journal. |
| L10 | [#537](https://github.com/berkeleynerd/silver/issues/537) adds negative controls and distinguishes genuine absence from dangling or unreadable work orders. The full audit retained five caller-only notices, `Failure` in `silver.adb` and `Match_Byte`, `End_String`, `End_Theory`, `Structural` in `silver_image_model.adb`. [#435](https://github.com/berkeleynerd/silver/issues/435) tracks automatic detection. |
| L11 | [#538](evidence/protected-objects-508-20261211/integration-review/utf8-roots-538.md) reproduces the rejection under a non-ASCII installation root. The two readers preserve opaque bytes on absolute dependency rows while checking the package specification separately. |
| L12 | The [Oracle](../oracle.md) limits pragmas in author source. The compiler owns the separate configuration, used with identical author bytes for proof and build. This is the documented implementation reading. It records no additional owner quotation, waiver or Oracle amendment. |
| L13 | [#539](https://github.com/berkeleynerd/silver/issues/539) documents and tests restrictions on repeating the enclosing package name. |
| I1 | Default priority 48 and ceiling 97 come from the target model. Non-nesting rests on the caller and call-free action rules. There is no dynamic lock-state model. |
| I2 | The source trace does not observe binary lock operations. The compilation premise concerns status and output bytes. |
| I3 | The protected derivation does not use `Contract.parseFaithful`. |
| I4 | The trusted libc boundary includes `C_System` and the two shell absence tests for missing entries and links. |
| I5 | Binder locking and dispatch settings are retained observations. The driver does not check them on every compile. |
| I6 | The source policy scans annotation pragmas. The separate `Logical_Equal` aspect on `Same_Coordinate_Digits` was reviewed directly. |
| I7 | `No_Functions` and three record declarations have whole-file coverage only. |
| I8 | Lean locates bodies by name. The selected reader names are unique on the reviewed input. General Ada scope resolution remains outside this selection. |
| I9 | Stopped attempts carry placeholder times. Use completed solver answers for timing and the recorded command and policy for the memory limit. |
| I10 | Ordinary protected-metadata fields have default values. No separate machine-checked historical equivalence is claimed. |
| I11 | The [language rules](../language.md#library-level-protected-scalar-object) describe visible earlier constants, hiding by members and name sharing between body state and cells. |
| I12 | Four array frame postconditions omit `Direct_Callees`. Every retained package edge must occur in the source direct-callee set. The producer may eliminate written calls. |

### Response to review #543

[Review #543](https://github.com/berkeleynerd/silver/issues/543) examined
`e6743ccba0`. We checked its seven findings against `00f9b2357b`, which
includes the [#532 repairs](#response-to-the-december-14-review). The
review identified no blocking defect in the single-caller scope of #417.
The [independent response review](evidence/protected-objects-508-20261211/integration-review/delivery-review-532.md#independent-review-of-the-response-to-543)
confirmed that the Linux evidence remains applicable.

| Finding | Decision and evidence |
| --- | --- |
| F1. Physical workers and producer | The [assurance statement](assurance.md#library-level-protected-scalar-object) names the physical reader, execution, contract, producer and workspace assumptions. A closed protected reading with the worker equations and contracts instantiated remains a proposal under [#542](https://github.com/berkeleynerd/silver/issues/542). |
| F2. Correspondence | The earlier classification predates the [ALI and Why refinements](../proof/Silver/ProtectedObserved.lean) and the [Main gate](../proof/Silver/ProtectedGateExecution.lean). They now connect the supported producer files to the same assessed receipt. Interpreted steps and manually reviewed meanings of pinned text both remain. [SPARK contracts](../src/silver_library_reports.ads) separately cover the raw report policy and its audited projection. |
| F3. Getter order | Keep the [sequential equality](../proof/Silver/ProtectedOrdinaryPrelude.lean). Both [initialization paths](../proof/Silver/ScalarControlPackageStart.lean) already use the entry store. Before admitting concurrent callers, [#418](ravenscar-tasking-plan.md#getter-observations-across-task-switches) must account for intervening writes through return and copy-back or prove that they cannot occur. |
| F4. Receipt equality | The [driver](../src/silver.adb#L622-L641) checks the result of `Assess` and rejects an unresolved ceiling. [#545](https://github.com/berkeleynerd/silver/issues/545) tracks making the equality with the assessment of `Last_Receipt` explicit in the static preconditions of both `Build` and `Publish`. |
| F5. Environment and layout | Retain the [stable project and typed layout assumptions](trusted-boundary.md#library-level-protected-object-boundary). The driver does not reread `program.gpr`. The work-order absence test depends on the shell and filesystem. Revisit the ceiling inequality with #418 and #421 before extending the Linux priority assumptions to other callers or targets. |
| F6. Solver cache | The provers share worker slots. [Cache evidence](evidence/protected-objects-508-20261211/integration-review/cache-budget-531.md) shows reuse of memory failures. It does not establish that contention caused a timeout to persist across worker counts. Use the [diagnostic procedure](proof-iteration.md#managed-interface) and track narrow prover margins in [#373](https://github.com/berkeleynerd/silver/issues/373). |
| F7. Capacity and validation | The [Linux evidence](#linux-x86-64-after-review-532) records a 64 MiB validation stack. This setting gives no general capacity bound. [#541](https://github.com/berkeleynerd/silver/issues/541) tracks evidence capture and [#119](https://github.com/berkeleynerd/silver/issues/119) retains the broader capacity work. The Lean audit used incremental objects and a fresh axiom check. |

## Boundaries of this increment

The [language rules](../language.md#library-level-protected-scalar-object)
and [catalogue](../catalogue/silver.json) describe one object of an
anonymous type. The shared package resource limits apply to all three
author units. The following choices keep the scope of #417 explicit.

| Form or interaction | Reason or remaining work |
| --- | --- |
| Named protected types, multiple objects, object aliases and additional private operations | One object gives each component and retained acquisition a unique owner. More instances need separate identity, visibility and lock-order reasoning. Neither the counter nor the mailbox requires them. |
| Array or record components, nonscalar parameters and computed component initializers | The proof uses initialized scalar cells with exact starting values and scalar copy-back. [#456](https://github.com/berkeleynerd/silver/issues/456) addresses ordinary package arrays. Protected aggregate storage and synchronization would need their own argument. |
| Defaults, overloaded signatures, inline formal constraints and expression-function completions | Matching one explicit scalar signature to one block body gives an unambiguous operation ordinal, declaration domain and completion. The ordinary package alternatives remain separate. |
| Calls, I/O, loops, nested routines and early returns within an action | Straight-line assignments and conditionals give a finite, call-free action with no nested acquisitions. A protected function has one terminal return. [#447](https://github.com/berkeleynerd/silver/issues/447) covers broader sequential control flow. |
| Getter results in other expressions or destinations, calls from ordinary functions, local routines or elaboration | A volatile read has one explicit scalar destination and one observable snapshot. Restricting initiators to Main and package procedures keeps the original caller, copy-back and acquisition order explicit. |
| Concurrent callers and persistent workers | [#418](https://github.com/berkeleynerd/silver/issues/418) covers static task declaration, activation and persistent loops. |
| Waiting entries, queues and Boolean barriers | [#419](https://github.com/berkeleynerd/silver/issues/419) covers permissible blocking, caller sets and bounded queue storage. The present mailbox reports success or failure without waiting on a barrier. |
| Real-time clocks and absolute delay | [#420](https://github.com/berkeleynerd/silver/issues/420) covers the clock boundary and safe timing arithmetic. |
| Scheduling, profile integration and output ownership | [#421](https://github.com/berkeleynerd/silver/issues/421) covers the integrated target and runtime decisions. Explicit priorities, interrupt handlers and dynamic ceiling changes are excluded here because this proof uses one environment caller at the default priority and one fixed ceiling. |

## Delivery assurance and validation

[PR #513](https://github.com/berkeleynerd/silver/pull/513) implements the
[admission and capacity rules](https://github.com/berkeleynerd/silver/issues/508),
[original declarations, initialization and configuration](https://github.com/berkeleynerd/silver/issues/509)
and [protected execution](https://github.com/berkeleynerd/silver/issues/510).
The [integration checkpoint](https://github.com/berkeleynerd/silver/issues/511)
covers the sole environment task, both direct and wrapped calls, the
protected operation bodies and the ordinary language compositions.
The [trusted boundary](trusted-boundary.md#library-level-protected-object-boundary)
identifies the runtime, physical reader, stable workspace and producer
assumptions. Tasks, waiting entries and scheduling remain separate work.

### Linux x86-64 after review #532

The [independent delivery review](evidence/protected-objects-508-20261211/integration-review/delivery-review-532.md#independent-delivery-decision)
accepted `81ed002d96` for publication. After the [response to #543](#response-to-review-543),
the owner authorized the [December 15 merge](https://github.com/berkeleynerd/silver/commit/85de4bb2f68364bb3b517197eda95da02041637d).
The merge preserved the complete tree of `8c510b4033`.

The [complete compiler verification](evidence/protected-objects-508-20261211/integration-review/native-full-532.md)
at `397e1cf5ee` covers the native inputs in `8ad2d8bbf8`. All 23,304
checks across 82 units passed and all 30,122 SARIF objects matched. The
six workers used a private copy of the same-policy solver cache and fresh
sessions. The incremental [complete Lean build and fresh audit](evidence/protected-objects-508-20261211/integration-review/receipt-review-532.md)
at `8ad2d8bbf8` covered 2,964 modules and 283,047 declarations.

The [full Linux suite](evidence/protected-objects-508-20261211/integration-review/applicability-532.json)
passed all 1,015 methods. The final assignment uses 982 of those results
and the 33 same-method passes on the integrated Lean sources. It includes
the saturating counter, the nonblocking mailbox and the [Singleton sample](../rosetta/s/singleton/silver.md).
The [delivery review](evidence/protected-objects-508-20261211/integration-review/delivery-review-532.md)
explains the input comparisons, applicability and remaining assumptions.
[Validation costs](evidence/protected-objects-508-20261211/integration-review/validation-cost-513.md#receipt-review-and-repairs-under-532)
include unsuccessful attempts. Native macOS validation remains independent.

### Linux x86-64 before review #532

The [independent delivery review](evidence/protected-objects-508-20261211/integration-review/final-delivery-review.md)
accepted the implementation and assurance at `5e8a4a7a2e` for one object
and a single environment caller. The reviewer confirmed that
[`c524313cea`](https://github.com/berkeleynerd/silver/commit/c524313cea)
resolved the publication condition. The language summary now lists the
catalogue entry, the protected owners and the conditional Main ceiling
witness. The assurance and trust descriptions identify the original package
snapshots and the separate compiler-owned configuration.

The [complete compiler audit](evidence/protected-objects-508-20261211/integration-review/native-full-531.md)
on `006bd7af11` passed 2,324 flow and 20,980 proof checks across 82 units.
Run `20261213T223647-e51b206cfa2b` took 27,601.789 managed seconds. It
started with no prior normal sessions or solver cache entries. The
[report policy](protected-objects-report-capacity.md) covers ownership,
initialization, ceiling, termination and retained calls. The driver and
independent auditor reject missing mandatory witnesses and unproved records
even on a successful tool exit. Coverage of variable arithmetic sites relies
on faithful generation by GNATprove. The independent audit also compares
the reports with SARIF and summaries.

The [independent native review](evidence/protected-objects-508-20261211/integration-review/terminal-native-review.md)
matched all 30,122 SARIF entries and resolved the premises of all 2,457
claims. Every group of solver attempts had a valid result. This includes
goals on which an individual solver timed out or exhausted memory. The
two earlier failed audits remain in the [cache investigation](evidence/protected-objects-508-20261211/integration-review/cache-budget-531.md).

The [integrated proof review](evidence/protected-objects-508-20261211/integration-review/integrated-proof-review-5cd946.md)
traced the component readers, ordered acquisitions and automatic discharge
argument for the original sources and selected tool job. After the four
reader contract edits, the [independent recheck](evidence/protected-objects-508-20261211/integration-review/independent-530.md)
confirmed full-domain coverage and exact Lean source bindings.
[Lean 4.34.1](evidence/protected-objects-508-20261211/integration-review/lean-complete-531.json)
checked all 2,932 project modules on `006bd7af11` with an incremental build
and fresh audit of 280,676 declarations. The audit allowed only
`propext`, `Classical.choice` and `Quot.sound`.

The [independent regression review](evidence/protected-objects-508-20261211/integration-review/independent-984.md)
accepted [984 methods](evidence/protected-objects-508-20261211/integration-review/affected-regressions-531.md)
across 70 modules at `bcfaec64f1`. The manifest checks cover 97 ordinary
programs, the counter, mailbox and [Singleton](../samples/rosetta_singleton/).
Singleton uses the same private Integer through direct and wrapper calls.
It is the only [newly supported Rosetta task](../rosetta/assessment-protected-objects-20261211.md).
The render places it at rank 90, bringing Stage 1 to 96 candidates and
the supported catalogue of Rosetta constructs to 22. The fourteen
tasking assessments retain their earlier requirements.

The [cost record](evidence/protected-objects-508-20261211/integration-review/validation-cost-513.md)
includes failed checks, rebuilds and overlapping work. Native macOS
validation is independent.
