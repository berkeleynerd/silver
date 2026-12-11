# Library-level protected scalar objects

## Status and scope

This is the admission and assurance design for #508, part of the owner-selected
#417 increment. The language specification and catalogue describe delivered
support. #509 owns original-source declarations, initialization and profile
selection. #510 owns operations, callers and their proofs. #511 owns the complete
delivery checkpoint. The counter and mailbox below are proposed Silver programs.
[Capability plan](ravenscar-tasking-plan.md#protected-object-delivery) ·
[Oracle](../oracle.md) · [Current package language](../language.md#bounded-library-packages)

## Source and elaboration

A protected application has the existing three author files, the selected
library package specification, matching body and Main. Main selects the package
through its existing context clause. Each file has its usual Silver
`pragma SPARK_Mode (On);` just inside the declarative part. All three together
share the 4,096-byte source and 63 arithmetic/concatenation operator limits.
Token boundaries, identifiers, ASCII case folding, per-expression operand limits
and file-local comment termination follow the current language. Single-file and
ordinary package programs select their existing admission and tool policies.

The new package form has the following order. Each repetition consumes original
source in its own unit. `N` and `P` stand for author identifiers, and each closing
identifier is mandatory and must match its opening declaration.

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
outside its grammar. This bounds object ownership and lock acquisition before
the later task and entry increments. [Ada RM 9.4](../references/ada/2022/RM-9-4.html)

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
Their names are distinct in that region. The singleton name is fresh in the
package, and all existing package-name and type-visibility restrictions apply.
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
Image, array component assignment or return is outside the
selected new syntax. SPARK treats a protected function as volatile and restricts
its external use to non-interfering contexts. Whole-scalar assignment supplies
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
invariant for every finite history. Ada permits simultaneous read-only actions,
which can overlap because neither writes. Each writer excludes readers and
other writers. Scalar input snapshots, result values and copy-back to ordinary
caller locations still follow the actual Ada call boundaries.

Separate calls may observe different cell values. The analysis never imports a
caller guard on a previous result into a new action. For example, an in-range
`Old` can justify `Old + 1` under a suitable guard. A second `New_Value :=
P.N.Read;` has the full result domain and needs its own guard. A wrapper calling
two getters gives two snapshots. A single procedure can return a coherent pair
through distinct `out` actuals. The complete program execution theorem for #417
must specialize the history argument to the actual environment task, its concrete
call order, argument/environment outcomes and external effects. Future task
activation and scheduling need their own source and progress arguments.

All calls from Main reach a protected action with no action held. All protected
procedures and functions are call-free. Consequently the held-application-lock
depth along every source call path is at most one, and acquiring another lock
while holding it is unreachable. No permitted action contains a potentially
blocking Ada operation. This property concerns the body. A competing caller
can wait for the object before beginning its action. A schedule-independent
bound on waiting time would require additional assumptions.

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

The #421 packet used the default full GNAT runtime on unprivileged Linux.
Its binder selected ceiling locking, FIFO dispatching, sequential elaboration
and blocking detection. The observed kernel threads used `SCHED_OTHER`. The runtime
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

```ada
-- metering.ads
package Metering is
   pragma SPARK_Mode (On);
   protected Counter is
      procedure Step;
      function Read return Integer;
   private
      Value : Integer range 0 .. 2 := 0;
   end Counter;
   procedure Twice;
end Metering;
```

```ada
-- metering.adb
package body Metering is
   pragma SPARK_Mode (On);
   protected body Counter is
      procedure Step is
      begin
         if Value < 2 then
            Value := Value + 1;
         end if;
      end Step;
      function Read return Integer is
      begin
         return Value;
      end Read;
   end Counter;
   procedure Twice is
   begin
      Counter.Step;
      Counter.Step;
   end Twice;
end Metering;
```

```ada
-- main.adb
with Metering, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Captured : Integer := 0;
begin
   Metering.Twice;
   Metering.Counter.Step;
   Captured := Metering.Counter.Read;
   Silver_IO.Put_Line (Integer'Image (Captured));
end Main;
```

The mailbox offers one full-domain Integer slot. An offer to an occupied
mailbox leaves the first value intact and reports `False`. A take returns the
previous occupancy and either the stored value or zero for an empty mailbox.
Both outputs describe the same protected action. A separate `Occupied` getter
captures the occupancy at its own call.

```ada
-- channel.ads
package Channel is
   pragma SPARK_Mode (On);
   protected Box is
      procedure Offer (Item : in Integer; Stored : out Boolean);
      procedure Take (Item : out Integer; Found : out Boolean);
      function Occupied return Boolean;
   private
      Value : Integer := 0;
      Full : Boolean := False;
   end Box;
end Channel;
```

```ada
-- channel.adb
package body Channel is
   pragma SPARK_Mode (On);
   protected body Box is
      procedure Offer (Item : in Integer; Stored : out Boolean) is
      begin
         Stored := not Full;
         if not Full then
            Value := Item;
            Full := True;
         end if;
      end Offer;
      procedure Take (Item : out Integer; Found : out Boolean) is
      begin
         Item := 0;
         Found := Full;
         if Full then
            Item := Value;
            Full := False;
         end if;
      end Take;
      function Occupied return Boolean is
      begin
         return Full;
      end Occupied;
   end Box;
end Channel;
```

```ada
-- main.adb
with Channel, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Status : Boolean := False;
   Item : Integer := 0;
begin
   Channel.Box.Offer (17, Status);
   if Status then
      Channel.Box.Offer (99, Status);
      if not Status then
         Channel.Box.Take (Item, Status);
         if Status then
            Silver_IO.Put_Line (Integer'Image (Item));
         end if;
      end if;
   end if;
   Status := Channel.Box.Occupied;
   if not Status then
      Channel.Box.Take (Item, Status);
      if not Status then
         Silver_IO.Put_Line (Integer'Image (Item));
      end if;
   end if;
end Main;
```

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
| Configuration and binary | Select the protected tool route from the accepted object's specification span. Keep the same byte-for-byte author units and selected runtime units throughout proof and build. Write an exact compiler-owned configuration containing `pragma Profile (Ravenscar);` and `pragma Partition_Elaboration_Policy (Sequential);`. The same GPR `Builder.Global_Configuration_Pragmas` and source closure must feed GNATprove and compilation. Bind the corresponding ALIs. Check project/configuration identity at the tool boundaries, and retain the proof/build flags, ALI restrictions and binder's `C/F/S` policies and blocking detection on the real protected route. [Actual driver](../src/silver.adb) · [Retained proof/build/binder route](evidence/ravenscar-feasibility-421-20261122/README.md#configuration-and-exact-producer-route) |
| Complete proof | Extend the public pipeline on the original bundle and protected configuration. Prove decidable membership, correct acceptance and rejection, finite execution under the runtime premises, complete source-derived Bronze/Silver obligations and their automatic discharge, and preservation by the bound native source/tool route. Include unused operations and ordinary functions/procedures, globals, caller/lock/termination checks, range and flow checks. Construct the source interpretation from the physical readers, their complete helper contracts and actual callees. A premise declaring the whole parse, correct effects, initialized state, coverage or discharge of the requested result would leave that conclusion open. [Existing physical source endpoint](../proof/Silver/ScalarExpressionCurrentSourceEndpoints.lean) · [Trusted producer premises](trusted-boundary.md#trusted-computing-base) |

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
resource premises. The companion derivation and producer controls are inputs
to #511's independent review on the actual implementation.
[Protected-report derivation](protected-objects-report-capacity.md) ·
[Preceding package envelope](procedure-runtime-effects-report-capacity.md#successor-calculation)

Delivery requires the focused native helper and caller checks, the complete
native compiler/runtime proof, actual-source Lean and axiom audit, exact-route
application proof/build/run positives, rejection and corrupted-report controls,
dense source/stack frontiers and ordinary regressions. Record the applicable
Linux inputs, runtime assumptions, capacity arithmetic, independent review and
disposition. #511 reconciles language, catalogue, examples, assurance, Rosetta
and remaining task/entry milestones against this design.
