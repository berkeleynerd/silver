# Scalar expression calls and ordinary operators

**Complete on Linux x86-64 and merged through PR #466, 2026-12-04.**
The owner selected [#444](https://github.com/berkeleynerd/silver/issues/444)
after the language-planning cleanup and instructed **“Proceed.”** The
[dated authorization](session-memory.md#2026-11-30--scalar-expression-calls-and-ordinary-operators-selected)
is on main through [PR #460](https://github.com/berkeleynerd/silver/pull/460),
merge `91bc7c0074`. [Milestone 29](https://github.com/berkeleynerd/silver/milestone/29),
**Scalar expression calls and ordinary operators**, is one delivery batch before
protected objects #417. The remaining Ravenscar order and immediate Jorvik
reassessment #422 then resume. The owner authorized the merge on December 4;
PR #466 merged as `a3951631f2`, with the same tree as reviewed publication
`d09b4ef706`. All 14 milestone issues are closed and milestone 29 is complete.
The [merge instruction](session-memory.md#2026-12-04--merge-scalar-expressions-and-promote-completed-outstanding-work)
also authorizes reconciliation of completed outstanding work.

This record describes the delivered bounded change to the current language and
its [delivery evidence](#delivery-assurance-and-validation).
[language.md](../language.md) and the [catalogue](../catalogue/silver.json) remain
authoritative for current support.
The [Oracle](../oracle.md) is unchanged: admission must be decidable, every
admitted program must automatically discharge all required obligations over all
permitted inputs and compositions, and the source admitted, proved and compiled
must be the same actual Ada/SPARK source. Samples do not establish that guarantee.

## Outcome and motivating programs

Allow the existing Integer/Boolean functions to compose as typed expression
operands, including nested actuals, declaration initializers and bounded Ada
expression-function bodies. Admit ordinary Integer operator spelling at already
delimited positions, unary signs on names, mixed precedence and `abs`, with
every intermediate checked. Checked left-associated same-level chains are
selected under the pinned producer premise described below. This shares the scalar reader, typed evaluation,
call ordering, effect summaries and actual-source proofs in one batch.

| Delivery driver | Required behavior and composition | Mapping gained |
| --- | --- | --- |
| [Tau function](../rosetta/t/tau-function/task.wiki), existing [sample](../samples/rosetta_tau_function.adb) | Preserve all 100 inputs `1 .. 100` and their divisor-count output; call `Tau(N)` directly in `Integer'Image` and the output expression. Keep its declared result interval `0 .. 100`. | Improve an already supported mapping; no new task count. |
| [Named parameters](../rosetta/n/named-parameters/task.wiki), existing [sample](../samples/rosetta_named_parameters.adb) | Preserve positional, reordered named, mixed and reversed-value calls and results `2, 2, 2, -2`; use direct Image calls and a safe nested named-call example. Inner declared result ranges must fit outer formal ranges. | Improve an already supported mapping; no new task count. |
| [Function definition](../rosetta/f/function-definition/task.wiki) | Define `Multiply` with two arguments returning their product, using separate explicit `in` formals and named Integer subtypes, for example inputs `-1000 .. 1000` and result `-1000000 .. 1000000`. Demonstrate ordinary `A * B`, the selected expression-body syntax and direct Image calls, with independent positive, negative and zero expected results. | One new delivered sample/assessment mapping with applicable proof/build/execution and task review recorded below. |

Function definition is already expressible using a block-bodied function and
temporary; its new mapping is a delivery/reassessment gain, not evidence that
#444 makes a formerly impossible algorithm expressible. A faithful
[Roots of a function](../rosetta/r/roots-of-a-function/task.wiki) sample is an
optional later choice, not a promised fourth delivery. Higher-order Function
composition is not unlocked: a fixed `F(G(X))` wrapper does not implement its
required function-taking/function-returning `compose` interface.

## Ordered increments

All five issues belong to milestone 29. Live status, implementation claims,
handoffs and run evidence belong on those issues; this table records the order
and completion boundary. An unfinished increment does not complete #444.

| Order | Increment | Completion and focused evidence |
| --- | --- | --- |
| 1 | [#461 Ordinary Integer operators and checked precedence](https://github.com/berkeleynerd/silver/issues/461) | Extend native/Lean grammar, interval operations and source correspondence for ordinary spelling, signs, `abs`, mixed precedence and checked left-associated same-level chains. Establish the narrow application advisory classification from the observed pinned producer. Distinguish subtraction/division association, sign precedence, signed minimum/`abs` overflow, static/empty cases, token boundaries and budgets. |
| 2 | [#462 Typed calls throughout executable scalar expressions](https://github.com/berkeleynerd/silver/issues/462) | Integrate typed calls at every executable position below, including both statement walkers, routine bodies, package calls, procedure output prefixes and transitive read/effect summaries. Establish complete contracts and full-domain Lean/source composition for declared results, argument-order independence, aliasing and hiding. |
| 3a | [#463 Initializer calls and declaration value semantics](https://github.com/berkeleynerd/silver/issues/463) | Establish the concrete-store/abstract-environment invariant, preserve legacy singleton precision and staticness, and cover scalar and downstream array/String/Character consumers, per-invocation locals and existing package frames. Focus-check changed declaration helpers, consumers and source endpoints. |
| 3b | [#464 Scalar expression-function declarations](https://github.com/berkeleynerd/silver/issues/464) | Admit the bounded body alternative for existing function signatures, including compatible package definitions/specification matching. Preserve actual author source; establish complete-domain body, ordering, termination/discharge and actual-source bridges, including the actual producer witness/report alternatives. |
| 4 | [#465 Integrated assurance, Rosetta samples and delivery](https://github.com/berkeleynerd/silver/issues/465) | Combine every increment at one stable checkpoint; complete native Bronze/Silver and Lean/source/module/axiom assurance, applicable regressions, faithful sample proof/build/execution and independent critical review; reconcile docs, catalogue, Rosetta metadata and unfinished scope. Publish a reviewable feature PR. |

The dependency order is **#461 → #462 → #463/#464 → #465**. The two declaration
increments share the resulting expression semantics; their contracts and source
interfaces must be coordinated even if their implementation work is separable.
Each issue includes implementation, focused verification, review and final
evidence-applicability checks. A newly discovered semantic mechanism requires a
recorded scope reassessment before another expensive integrated run.

## Semantics and preserved boundaries

Functions retain current signatures, declared domains, visibility and effects.
Integer results contribute exactly their complete declared result interval;
neither a literal actual nor a callee body returning a literal narrows it.
Boolean results carry no predicate relation about arguments, scalar ranges,
String bounds or input validity. Function calls remain non-Ada-static, including
calls with singleton result subtypes. Every callable, including unused bodies,
is checked over its full declared formal/state domains.

Every explicit actual is checked against the same incoming state. Named order,
nesting or a preceding Boolean actual cannot establish facts for another
actual. Ordinary reached short-circuit guards retain their existing rules;
an opaque Boolean call cannot act as such a guard. Propagate reads through
nested actuals and earlier calls, including hidden package-state reads, into
the caller's effect and writable-alias checks. Procedure calls remain statements;
writable actuals remain distinct mutable bare scalar names with the existing
copy-back rules. Package functions remain read-only.

Earlier-only calls still exclude direct/indirect recursion. Finite loops and
call ordering must yield actual evaluators and termination/discharge proofs;
an assumed result oracle or a model unconnected to source is insufficient.
Preserve ordinary hiding, unqualified earlier-completed package calls, qualified
Main calls and the no-parentheses spelling of zero-formal package functions.
The expression-body form is ordinary `function F (X : in T) return R is (E);`,
with existing signatures and no local declarations. Package-body completions
retain matching earlier specification signatures, completion order and existing
zero-formal forms. Expression-function definitions directly in package
specifications remain excluded to preserve the current explicit spec/body shape.
Zero-formal Main-local functions, new signatures, defaults, overloading,
higher-order values, new I/O and broader package/frame forms are not added.

The complete application keeps its **4096-byte source**, **64 embedded-expression
operand** and **63 program-wide arithmetic/concatenation operator** limits.
Use one function application as one leaf of its enclosing scalar expression,
with each typed actual retaining its existing independent expression cap and
all nested arithmetic charged once to the source-wide operator budget. This
preserves existing whole-RHS calls with more than 64 separate formals/actuals;
charging all descendant actual leaves to one enclosing cap would be a different
intentional language change. Prove this accounting and nesting behavior rather
than introducing a call-depth cap. Parentheses do not change Ada meaning or
justify changing static/empty-domain legality rules.
Exponentiation and a cap increase are not part of this batch; #92's capacity
deferral remains in force.

### First producer round and association decision — 2026-11-30

The lead reports experimental managed run `20261130T143038-51c75f636c21`, using
the exact application proof switches with `--no-inlining` and one worker.
Eight bounded functions produced 13 proved checks. Four ungrouped same-level
chains (`+`/`-`, `*`/`/`, `/`/`mod`, and `rem`/`*`) produced exact hidden
`warn_error` operator-reassociation records; explicitly grouped, mixed-precedence,
signed-`mod` and `abs` cases did not. Retain its original sources, command and
native JSON/SARIF reports with the #461 producer evidence before final validation.
This is experimental producer discovery, not canonical helper or complete
capability assurance.

Select checked **left-associated same-level chains**, with every intermediate
checked and parentheses preserving grouping. Unary sign applies to the whole
first term under Ada's grammar: for example `-5 mod 3` is `-2`, whereas
`(-5) mod 3` is `1`. Preserve the special directly signed Integer minimum and
independently reject out-of-range static subexpressions. The existing
[pinned GNAT/SPARK boundary](trusted-boundary.md#audit-of-the-boundary) documents
that GNAT does not exercise Ada's arithmetic-reassociation permission and that
GNATprove follows GNAT's association. The application extension must classify
only the exact producer-derived advisory, with matching native/SARIF identity
and provenance; it contributes no discharged check and excuses no missing or
failed obligation. Compiler-only classification does not already admit it for
applications. Complete semantic/discharge and actual-source arguments and
independent critical review remain required. No Oracle amendment or blanket
warning allowance is selected.

### Initializer value model

The selected design separates source execution from admission abstraction.
At runtime, each declaration evaluates against the current concrete store and
captures its actual value in source order; later writes do not change a prior
snapshot. Routine locals are freshly initialized on every invocation. Admission
uses abstract intervals, Boolean information and String/array shape facts that
must contain every corresponding concrete value. The invariant connecting these
stores must compose across declarations, actual evaluation, calls and body entry.
A declared result range is not an exact runtime value: do not evaluate one input
at admission, choose a range endpoint or substitute hidden source.

Call-free declaration rules must retain their existing exact singleton precision
and separate Ada-staticness classification. A call may introduce a non-singleton
abstract value; copies and subsequent expressions must safely propagate that
information while preserving concrete runtime snapshots. Keep the current
executable-body widening rules for mutable objects and the full-domain checks
of routine bodies. Repeated/captured calls do not gain unproved value correlations.

Explicitly cover Integer and Boolean initializers and downstream aggregate,
Image, slice and Character-index consumers. Existing fixed String rules still
require exact inferred endpoints and length; a non-singleton result interval
does not waive those checks. Static constraints/aggregate choices remain static.
The [initializer design and contract inventory](evidence/scalar-expression-calls-444-20261130/design/initializer-intervals-463.md)
specifies per-cell intervals, raw partial-prefix contracts, scoped name masks,
immutable flow refinement and the ordered concrete/abstract fit invariant.
The #463 implementation and proof connect these abstract intervals to the
source-ordered concrete values used when admitted initializers execute.

Closed Main-local routine initializers may call earlier functions only using
their currently permitted initializer operands: literals, earlier locals and
admitted type metadata. Reading formals, outer objects or package values in
those initializer frames remains [#446](https://github.com/berkeleynerd/silver/issues/446).
Package routines already bind formals and captured state before local
initialization; their existing frame must be handled separately. Main's
declaration execution occurs when Main is invoked after library elaboration;
assess qualified package calls there under the initializer model. Package
specification/private-state object elaboration retains its existing exclusion of
callable initialization and adds no executable elaboration statements or pragmas.

## Position and residual-scope matrix

This matrix records delivered coverage and retained limits for the identified
positions and interactions. The [delivery checkpoint](#delivery-assurance-and-validation)
links complete assurance, focused evidence and accepted regression coverage.
Scoped successors and deliberate limits retain their reasons under
[planning](planning.md#delivery-batches).

| Position or interaction | Delivered coverage or retained limit | Issue or disposition |
| --- | --- | --- |
| Scalar Integer/Boolean assignment; arithmetic/grouping | Typed call results under ordinary operators and Boolean forms; retain destination ranges and incoming target reads. | #461/#462 |
| `if`/`elsif`, relations, Boolean logic | Both relation operands; bare/grouped Boolean calls; `not`, eager and short-circuit forms in every existing enclosing scope; no exported call predicates. | #462 |
| Ordinary function terminal return | Integer/Boolean expression calls, nested calls and operators; retain single terminal return, full result domains and nonempty Integer result rules. | #462 |
| Image and String consumers | Calls in `Integer'Image` under existing output, concatenation, String assignment and comparison positions. Initializer consumers use the concrete-store/abstract-environment declaration model. No new String/Character results or conversion. | #462/#463 |
| Integer/Boolean array-cell RHS | Typed call expressions/conditions with incoming-state index/RHS checking; preserve component semantics and enclosing-scope availability. | #462 |
| Integer/Boolean array read/write subscript | Safe declared call-result intervals and ordinary spelling. Existing recursive array-read restrictions propagate through actuals, including named-array interactions, without admitting otherwise excluded component reads. | #461/#462 |
| Character read and String element target index | Scalar calls in fixed-bound String indexes with existing bound/nonempty checks; dynamic-length indexing stays excluded. | #462 |
| String slice endpoints | Calls wherever existing nonstatic endpoints are legal; retain static conditional-region endpoints and exact-bound requirements. | #462/#463 |
| Counted-loop lower/upper bounds | Both bounds, reverse/null/nested loops. Capture before mutable widening and retain binder hiding. Array reads inside call actuals retain the constant/read-only-component bound restriction. | #462 |
| Scalar input actuals and named-array inputs | Positional/named/mixed/reordered nested scalar calls; preserve same incoming state, exact named-array identity, bare array inputs, writable bare-name and transitive alias rules. | #462 |
| Procedure ordered `out` prefix | Calls in Integer/Boolean RHSs using the same pre-output frame for every prefix expression; no direct or nested actual read of any `out`, including a previously initialized output. Preserve order and full declared writable ranges at ordinary body entry. | #462 |
| Main scalar declaration initializer | Concrete ordered snapshots and sound abstract declared-result values, including qualified package calls, prior-value copies and Boolean results; retain self/forward/cycle exclusion. | #463 |
| Main array aggregate component initializer | Integer and Boolean components under the declaration invariant; exact existing aggregate forms, static singleton choices and storage bounds remain. | #463 |
| Main String/Character initializer | Nested Image arguments, slice endpoints and Character indexes; preserve exact String endpoint/length and fixed-bound index rules. | #463 |
| Main-local routine scalar initializer | Earlier-call results over existing initializer-readable operands, with per-invocation snapshot semantics; formal/outer/package access remains outside this batch. | #463; broader frame #446 |
| Package-routine scalar initializer | Earlier-completed calls in the existing formal/capture frame, including zero-formal calls and full declared state/formal domains. | #463 |
| Expression-function declaration/body | Existing Main-local and package-body Integer/Boolean definitions, nested calls, ordinary operators, matching specs and exact author source. Producer termination/report alternatives are covered by the final checkpoint. Package-spec definitions remain excluded to retain explicit body completions. No hidden ordinary-body rewrite. | #464 |
| Package constant/private-state object elaboration | Package elaboration keeps its existing call-free dependency model. | Deliberate existing package limit |
| Ada-static bounds, choices and guard thresholds | Ordinary operator spelling/`abs` subject to static legality; user calls remain nonstatic even for singleton result ranges. | #461/#463; retained Ada-static boundary |
| Same-level operator chains | Checked left association selected from the first producer round. The narrow application advisory classification and complete semantic/source/discharge evidence are included in the final checkpoint. Preserve explicit grouping and all intermediate checks. | #461 |
| Broader signatures, effects and routine frames | No new String/Character/array results, writable arrays, captures, nested declarations, I/O, early returns or general recursion; these are independent forms rather than prerequisites for this typed surface. | Deliberate bounded scope; #446 retains its frame remit |
| Protected getters and time operators | A protected getter occupies the whole right-hand side of an eligible scalar assignment. Time operators remain planned. | [#417 getter rules](protected-objects.md#operations-and-callers) · [#420](https://github.com/berkeleynerd/silver/issues/420) |

## External design review decisions — 2026-11-30

The owner-authorized Fable 5.2 Max review supports the core architecture but
requires predictive dispatch before nested calls, checked flow-indexed call
evaluation and one authoritative assignment reading. The
[complete response](reviews/review-scalar-expression-design-20261130.md)
dispositions every item; #467–#469 track the concrete design repairs within #462.
Use the existing 16 MiB Linux stack setting, preserving the earlier 8 MiB
measurements as individual regression observations. Prefer flat typed helpers,
point lookup and one committed payload descent, with call-free agreement first.

For #463, select per-cell array intervals and an ordered abstract initializer
fold related to separate per-execution snapshots. Keep singleton freezing
premises intact. Allow guard refinement of immutable interval-valued Integer
objects uniformly across the three scopes, independently of assignment
writability. This preserves old singleton behavior and the existing convex
interval limits. The initial and deep expression-function producer controls pass; the
[matched controls](evidence/scalar-expression-calls-444-20261130/deep-expression-functions/README.md)
show that added function-definition axioms can substantially increase solver
time even when the complete portfolio succeeds. The enriched-context source
argument and final producer/capacity derivation remain open.

## Decisions before dependent implementation

1. **Producer coverage and advisory implementation (#461).** The first round
   selects checked left association; establish its complete source/discharge
   argument and exact application report classification. Retain producer cases
   distinguishing safe left association from an overflowing alternative, unary
   sign precedence, Integer minimum/`abs`, static folding and empty-domain rules.
   Expression functions need their own observed safety/termination/report
   inventory in #464; the first arithmetic probe does not settle it.
2. **Initializer abstraction (#463).** Settle how nonsingleton Integer/Boolean
   values, arrays, repeated copies and fixed String consumers are represented
   while retaining legacy singleton precision, source-order snapshots, staticness
   and body widening. Prove the concrete-store/abstract-environment invariant
   before extending the affected reader/consumer contracts.
3. **Composition details (#462/#464).** Preserve recursive array-read restrictions
   inside subscript/bound call actuals and prove the selected call operand
   charging. Implement compatible package-body expression-function completions
   without expanding elaboration or #446 frames. Confirm their actual producer
   safety/termination/report inventory and prove the corresponding source bridge.

Resolve these questions in this record and the affected issue before committing
to an implementation that depends on the answer. They are bounded design work
within the owner-authorized batch, not additional approval ceremonies.

## Verification, reuse and shared delivery checkpoint

Use the installed working tree and host-specific paths reported by
`scripts/dev.py paths`; the lead owns tool/cache/workspace preparation. Preserve
other hosts' `.tools/<host>/` and `.silver/<host>/` artifacts. The planning host
was observed as Linux x86_64; native validation must report the platform actually
used, and retained Linux ARM64/macOS evidence is a distinct claim.

Before any expensive integrated native or Lean run, read the managed summary and
establish successful focused verification for every new helper's complete
contract and each changed helper contract, including affected callees/callers
and all permitted failure/empty states. Use canonical `dev.py prove --unit FILE`
or `--subprogram FILE:LINE`, inspect the policy and complete-helper coverage, and
batch relevant full-domain Lean targets. A pending/failed helper contract blocks
the broad checkpoint. Experimental direct GNATprove probes discover producer
behavior; they do not become canonical helper or complete assurance evidence.

The focused map must cover native scalar/condition/declaration readers, both
statement walkers, package-call/effect paths, native report coverage and every
changed downstream initializer consumer. Corresponding Lean work must cover raw
author-source parsing/evaluation, precedence, typed calls, complete-domain body
semantics, initialization, termination, automatic obligation discharge and
composition with every admitted source position. Review source-shape pins with
the actual source and semantic changes; changing a pin alone proves nothing.

Reevaluate source-derived producer/report capacity before integration. The old
per-call `source_bytes / 5` charging used statement boundaries and does not cover
short nested calls or bare internal zero-formal package results. Separate
procedure/write-site charging from source-distinct function occurrences and
reprove their joint conversion/check-site bound without charging a token twice.
Account for `abs`, expression-body returns without a `return` keyword, implicit
producer formulas and advisory multiplicity, and retained package reports after
projection. Establish the actual representation/resource bound, including deep
expression/call stack use; unchanged admission caps alone do not prove it.

Reuse matching successful evidence only after checking its exact relevant inputs,
tool configuration, dependency coverage and obligation/report inventory under
[development.md](../development.md#proof-loop-and-validation). The shared scalar
reader and source certificates are the main expected common costs: integrate
stable native/Lean edits before the final actual-source checkpoint rather than
repeating it for each sample or declaration syntax. Changed compiler/contracts,
raw-source models, report policy or selected library dependency inventories
require fresh affected evidence; unchanged sample-only metadata does not require
an unrelated compiler proof rerun. Focused successes never replace the complete
native audit, source correspondence, provenance or module/axiom audit.

At the stable combined checkpoint, complete native Bronze/Silver assurance,
Lean/actual-source and module/axiom assurance, applicable regression coverage and
sample application proof/build/execution. Extend existing position matrices in
`test_scalar_functions.py`, `test_scalar_procedures.py`, `test_library_packages.py`
and `test_integer_division.py`; preserve range, hiding, named-argument, transitive
alias, static/empty, array/index, String/Image, source and operand-budget boundary
tests. Initializer regressions must distinguish same-source/different-input
results, snapshots, nonstatic constants and package elaboration rejection.

Reserve within the shared **eight-CPU allocation**, including every native worker,
Lean process thread and concurrent managed reservation. Use allowed guest CPU IDs
and enforce affinity/cpuset for existing threads and descendants; use bounded
counts and the required resource reason when automatic allocation exceeds that
ceiling. Serialize dense runs that cannot share it. Preserve productive jobs,
failed/interrupted run inputs and successful matching evidence; state the reason
for an identical-success expensive rerun. Follow the existing diagnostic ledger
and reassess uncertain proof design after repeated unsuccessful repairs.

Independent critical review must assess source semantics/correspondence,
association, initialization, argument-order independence, transitive effects,
aliasing and full-domain automatic discharge, followed by delivery reconciliation.
Record exact implementation/review targets, managed run IDs, evidence reuse,
failed/interrupted attempts and repair causes on the issues with detailed
evidence here. At delivery record elapsed time, overlapping runs/pauses,
expensive checkpoint attempts and actual mapping gains separately from improved
samples. Actual final results are recorded in the delivery checkpoint below.

## Documentation and Rosetta closure

At #465 delivery, update language, generated catalogue, this record, samples,
roadmap capability status and precise Rosetta metadata together. Review existing
`scalar-functions`, `scalar-procedures`, `named-scalar-arguments` and
`bounded-library-packages` descriptions for changed placement rules. A precise
`scalar-expression-calls` identifier and, if useful, `ordinary-scalar-expressions`
may describe the delivered fragment; initializer/expression-function inclusion
and checked left association must be explicit. Do not mark broad `functions`, `packages`
or other coarse identifiers supported merely because these samples are delivered.

Rewrite affected task approaches, summaries and review metadata from the actual
validated samples; remove stale prepared/pending claims. Update the assessor's
today's-language description and source records, run
`python3 rosetta/refresh.py --render`, and reconcile stage issue constructs and
Stage fields under [planning](planning.md#rosetta-progression). Record Function
definition as a new mapping only after faithful task review and application
evidence; Tau/Named parameters remain improvements to existing mappings.

Reconcile every matrix row against actual language restrictions and evidence.
For identified unfinished forms/positions/interactions, retain a scoped open
successor or a deliberate reasoned limitation; a generic umbrella/stage link or
exclusion sentence alone does not close the accounting. The other inventory
proposals remain Backlog, and this batch does not authorize their implementation.

## Agent settings and evidence labels

| Work | Selected/planned model and effort | Reporting boundary |
| --- | --- | --- |
| This documentation implementation | GPT-6.1 Sol, Extra High, selected by the lead | Selected control setting; the live runtime model/effort is not independently exposed. |
| New contract/proof design, uncertain diagnosis and source correspondence | GPT-6 Astra, Max | Required project starting point; record actual selections and evidence on the issue before the work. |
| Established substantial implementation/proof | GPT-6.1 Sol, Extra High | Return to this category after unresolved design is settled. |
| Independent critical proof/contract/source review | GPT-6 Astra, Max | Independent review target and evidence must be recorded separately from implementation. |
| Routine monitoring/evidence coordination | GPT-6.1 Sol, High | More reasoning does not accelerate a running proof job. |

The latter rows are planned settings, not claims that agents were launched.
Runtime setting telemetry, model billing and cost/token totals are unavailable
to this documentation subthread; do not infer them from selected labels or saved
defaults. This plan was prepared by static document/issue inspection only: no
build, test, native proof or Lean proof was run for it.

## Delivery assurance and validation

### External-review repair, December 4, 2026

The repaired implementation at `b8d8e04727` closes the missing sequential
output-assignment correspondence in both Main-local and package procedures.
Its public single-file endpoints return all five existing source checks.
The complete incremental Linux x86-64 run `20261204T000127-b21bb6ba0e1c` audited
2,521 project modules and 260,567 declarations. Input reconciliation
retains the 22,324-check native result. The independent regression review
accepted 864 retained and 15 freshly exercised identities, covering all 879.
[Validation records](evidence/scalar-expression-calls-444-20261130/gemini-response/README.md)
[External-review findings and disposition](reviews/review-c266f90cd0-gemini-response.md)

### Earlier December 3 delivery

Linux x86-64 validation covers implementation snapshot
`d5ad252c3851d2ce365a5aadc0e496d0b2e4a96f`. The owner authorized delivery
through a reviewable [PR #466](https://github.com/berkeleynerd/silver/pull/466).

- **Compiler and library proof.** Native run `20261202T150232-bff294c5404c`
  discharged 22,324 checks across 81 units and 1,407 entities, with zero
  justified or unproved checks. Every timeout or memory-limited solver attempt
  had a Valid alternative on the same proof-tree node under the 60-second,
  1,000 MiB policy. All 154 native repository files in the working tree and
  committed snapshot, and all 12 selected tool binaries, matched the
  successful run. [Native evidence](evidence/scalar-expression-calls-444-20261130/README.md#native-completion-and-static-header-callers--december-3-0041-utc)
  [Final input comparison](evidence/scalar-expression-calls-444-20261130/native-terminal-20261203/final-delivery-input-comparison.json.gz)
- **Complete Lean and source audit.** `20261203T154755-d65493df8f4c` checked
  all 2,516 project modules and audited 260,388 declarations. The audit found
  only `propext`, `Classical.choice` and `Quot.sound`. All 2,626 captured
  sources, two tools and 2,518 prepared inputs matched. The incremental check
  reused verified objects with two workers, two Lean threads per process and
  a 24 GiB per-process ceiling. Its build took 16.269 seconds and its fresh
  audit took 8.697 seconds. Separate kernel replay was outside this run.
  [Complete record](evidence/scalar-expression-calls-444-20261130/README.md#complete-native-input-and-lean-assurance-december-3-at-1549-utc)
- **Repair history.** Complete attempt `20261203T014526-6ff4a50c1a64` was
  interrupted after stale package-source checks and an initializer grammar
  mismatch surfaced and three processes exited 137 during severe host memory
  pressure. The repaired helpers passed `20261203T022911-59747774204d`.
  Two checks reached the 24 GiB kernel limit in `20261203T023607-325a774cb4fe`
  and passed at the same ceiling in `20261203T122217-eea517b60cb8` after
  splitting the 292-token flow contract into lexical clauses. All twelve
  newly imported audit leaves passed `20261203T123331-2f4fbd1af155`.
  The next package attempt, `20261203T123518-17aee2401af5`, hit the same
  limit at the 333-token `Expression_Step` declaration. Its repaired complete
  module passed `20261203T142211-e88fc58fb393` and all six package/public
  callers passed `20261203T153748-0fbd869f8f8d`. The second complete attempt,
  `20261203T153939-82d8e6363584`, stopped on adjacent declaration comments.
  The corrected source bridge and both direct callers passed
  `20261203T154626-cc1d64e6219b` before the successful complete audit.
  [Kernel-limit evidence](evidence/scalar-expression-calls-444-20261130/README.md#expression_step-contract-recovery-and-package-callers-december-3-at-1539-utc)
- **Regression coverage.** The original 873-identity full run
  `20261202T131914-f4affa55c834` remains failed. The accepted final inventory
  comprises **832 applicable retained successes and 42 fresh successes**,
  covering 874 distinct identities. The replacements are four counted-bound
  tests, one nominal-array initializer, 25 proof-dependent tests and 12
  Rosetta tests. `20261203T155436-cce31f307344` passed all 25 final selectors
  with the documented 16 MiB Linux stack, including the expanded audit-root
  private-axiom fixture. The earlier 24-test run used pre-repair inputs and
  the additional successful 25-test run used an 8 MiB stack. The final
  Rosetta render `20261203T160049-e687acc47f95` and all 12 fixture identities
  in `20261203T160115-90e6b1ca9f27` passed on the delivered metadata.
  [Regression acceptance](reviews/review-scalar-regression-closure-20261203.md)
- **Independent review.** Claude Fable 5.2 Max reviewed the four documented
  proof boundaries at `d8e5161c27`. Its missing Main dispatch gate was added
  to `WorkerSource.Sources`, and the source wording now identifies the
  current package source aggregate. The Fable response retains the native
  contract and scanner-result reasoning and the final wording disposition.
  Subsequent Astra Max reviews checked the migrated source gates, audit-leaf
  inventory, all 292 flow-contract tokens and seven wrapper fields, and the
  complete `Expression_Step` selection against the authoritative Ada.
  Closing review reconciled the final source delta, native input binding,
  exact Lean module inventory and assumptions. [Fable review and response](reviews/review-scalar-final-proof-20261203/README.md)
  [Source migration](reviews/review-scalar-source-repair-20261203.md)
  [Flow contract](reviews/review-scalar-flow-contract-memory-20261203.md)
  [Expression step](reviews/review-scalar-expression-step-transport-20261203.md)
  [Closing source and evidence review](reviews/review-scalar-closing-source-evidence-20261203.md)

The source chain uses `ScalarExpressionCurrentSourceEndpoints` in
`Silver.ScalarFunctions.Initializers.CurrentSource`. Its `packed` theorem
carries `ApplicationPackageSourceBridge.Actual.CheckedSource` with the
worker-backed checked execution for the same workers. The retained
`ApplicationPackageOriginal.Model` pipeline is conditional on the supplied
libraries and reader identities. The trusted boundary records the native
contracts, physical-reader and tool premises.
[Assurance argument](assurance.md#bounded-library-packages)
[Trusted boundary](trusted-boundary.md#source-correspondence-and-semantic-assumptions)

The three sample sources, manifest cases and focused application evidence
retain the exact task interfaces and outputs. Function definition adds one
faithful mapping, taking Stage 1 from 93 to 94 compared with the target on
main. Tau function and Named parameters improve existing mappings. The
supported identifier is `scalar-expression-calls`. Broader functions,
packages and higher-order Function composition have their own scope.
[Sample assessment](../rosetta/assessment-scalar-expressions-20261130.md#final-delivery-reconciliation--2026-12-03)

The matrix above records the positions delivered and their bounds. Main-local
initializer frames beyond the bounded model remain with #446. Package
specifications contain function declarations. A matching package-body
completion may be an expression function. Package
object elaboration stays call-free. Calls remain nonstatic in Ada-static
positions. Wider signatures, writable arrays, captures, routine I/O, early
returns and recursion remain independent capabilities. The protected package
form defines the eligible whole-assignment use of a getter. Time operators
remain in #420. [Protected getter rules](protected-objects.md#operations-and-callers)

The final required managed test ended 73 hours, 35 minutes and 54 seconds
after authorization PR #460 merged. That wall interval includes the recorded
service-restart pause and overlapping proof, regression and review work.
The two full native attempts, failed original full regression, three complete
Lean attempts, focused repairs and exact outcomes are retained separately.
Earlier dated status records preserve what each checkpoint had established.
[Implementation rounds](#implementation-rounds)
[Evidence and attempt history](evidence/scalar-expression-calls-444-20261130/README.md)

## Implementation rounds

Draft [PR #466](https://github.com/berkeleynerd/silver/pull/466) carries this
batch. The [first evidence packet](evidence/scalar-expression-calls-444-20261130/README.md)
retains the design reports, producer inputs, original outputs and failed attempts.
The [independent association review](reviews/review-scalar-operators-association-20261130.md)
accepts the existing pinned premise and records the remaining evidence limits.
The checkpoint above records final support and evidence. The dated rounds
retain their original scopes and outcomes.

| UTC, 2026-11-30 | Work and selected settings | Result and next check |
| --- | --- | --- |
| Planning through 14:35 | Native contract and Lean/source design: Astra Max; inventory and plan: GPT-6.1 Sol Extra High. Lead selection was not recorded; runtime telemetry and token/cost totals were unavailable. | Authorization reached main in #460. Milestone 29 and #461–#465 created together; all named positions and the shared checkpoint are in the committed plan. |
| 14:30–14:39 | Lead producer discovery and auditor implementation; native designer checked raw records; independent premise review: Astra Max. | Main and package discovery probes pass after two invocation/source-fixture repairs. Exact application advisory policy and seven new/affected Python auditor tests are committed. The retained discovery inputs are not themselves Silver-admitted examples. |
| 14:36–14:48 | Native parser/contracts: Astra Max; typed `abs` semantics: Astra Max. | Native candidate `94a5724dd6` builds. The first focused Lean union passes at `8eac79c72c` in run `20261130T144320-1360e294a816`, auditing 7,735 declarations. This covers the typed interval/obligation foundation, not the complete source grammar. Seventeen admission/auditor tests expose two fixture errors, corrected without changing admission; their reruns pass. |
| 14:48 onward | Native/source diagnosis and independent implementation review: Astra Max. | A new near-source-limit grouped initializer raises STORAGE_ERROR at the inherited 8 MiB stack. Repair grouping without reducing source capacity before expensive proofs. `0a7a74439d` separately fixes a same-cursor ghost termination rank and uses the established opening-character spelling required by source-certificate extraction. Actual-source helper checks and the stack repair remain in progress. |
| 14:54–15:00 | Native grouping repair and focused behavior checks: Astra Max; routine monitoring retained separately. Runtime telemetry and token/cost totals unavailable. | `4164fc9cb6` removes the candidate's 2,004-level grouping stack regression at the 4,096-byte source boundary. Eleven repair probes and the combined 27-test selection pass. The numeric Lean source bridge `f810a35222` passes 3,289 audited declarations; this does not complete the scalar reader certificate. |
| 15:02–15:12 | Native complete parser contract diagnosis/repair: Astra Max selected. | `20261130T150211-2f78791897a8` fails precisely two assertions at `:574:38` and `:678:38`. `9cfb5a9553` materializes fresh current-cursor Static ghost calls; `20261130T151016-ebb3beb768e7` then passes all 33 owned entities, 63 flow and 433 proof checks in 115.79 s. The failed 383.28 s attempt remains failed. |
| 14:58–15:17 | Budget/source and grammar foundations: Astra Max selected. | After a missing local unfold and independent grammar failures, the fresh budget batch `20261130T151257-66d7a3ab0489` passes 25,143 declarations in 19.53 s; `bddad70b85` imports as `a7ca69210c`. Grammar foundation `cab6d89143` passes 3,874 declarations in `20261130T151615-edeac8c47e91` (19.42 s). Public reader/source correspondence remains pending. |
| 15:13–15:17 | Serial affected native contracts: Astra Max selected. | Whole `Silver_Scalars` passes 28 flow / 17 proof; complete `Work_Tail`, `Within_Work_Budget` and `Charge_Unit` checks pass 2/43, 2/90 and 8/29. Exact scope, times, allocations and retained failures are in the [packet](evidence/scalar-expression-calls-444-20261130/README.md). These successes establish focused contracts, not the complete assurance checkpoint. |
| Evidence retention after these rounds | GPT-6.1 Sol High selected; live runtime telemetry unavailable. Lead runtime model/effort and whole-team token/cost totals unavailable. | Original run events/logs and relevant native/Lean artifacts are retained with hashes. This documentation subthread runs no build/test/proof and compresses on one CPU. The separately managed Fable 5.2 Max design review of `9cfb5a9553` is still running; no review result is claimed. |
| 15:17–15:40 | Serial policy contracts: Astra Max selected; runtime telemetry and token/cost totals unavailable. | `Record_Policy`, `Record_OK`, `Raw_Record_Policy` and `Mixed_Record_Congruence` pass complete single-helper checks at unchanged `9cfb5a9553`, with 2/145, 2/155, 2/1 and 1/104 flow/proof records. This brings the retained native focused summary to nine green scopes. Five unchanged callers are explicitly deferred to the final #462 shared-reader contract shape before integration. |
| 15:21–15:32 | Public grammar foundations: Astra Max selected. | Scalar, array-expression and array-mode/shape grammar targets pass 3,860, 3,934 and 6,877 audited declarations in `20261130T152152-b48162488ce2`, `20261130T152706-8399a397a97a` and `20261130T153129-0e443896e966`. Imports `12e7c14085`, `8aba08cb79` and `2d723ba0f7` put raw public readers on common precedence; effects/concrete interpreter/whole-source correspondence remain pending. |
| 15:41–15:43 | Incremental build, catalogue render and focused application tests; lead runtime model/effort unavailable. | `20261130T154136-2a165d2681fc`, `20261130T154224-e290c326d691` and `20261130T154307-d63d8d45543a` pass; the last executes ten tests. Captured tracked source/script/test/catalogue hashes match later commit `419b78a985`. These do not establish the complete feature or assurance checkpoint. |
| 15:44–15:45 | #464 experimental producer discovery: Astra Max selected; runtime telemetry unavailable. | Local and package expression-function probes succeed; the package Main has the exact reassociation advisory. An unused unsafe-result function produces the expected range-check failure. Original proposed sources, three terminal runs and native/SARIF reports are retained in the [second packet checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#second-bounded-checkpoint--2026-11-30-through-1545-utc). They establish producer behavior, not Silver admission. |
| 15:17–15:44 external design review | Fable 5.2 Max selected, applied and observed; CPU 5; read-only tools. Vendor-reported elapsed 1,656.14 s and cost $16.6403966; token categories retained in execution metadata. | Review of `9cfb5a9553` completed with 55 Read / 9 Glob / 22 Grep. Original report/prompt/submitted designs are retained. N1 dispatch re-reading, L1 evaluator and L3 assignment-interface findings require lead disposition; this is not final implementation acceptance. |
| Second bounded evidence checkpoint | GPT-6.1 Sol High selected; OpenAI runtime telemetry and whole-team token/cost totals unavailable. | Retains the original submitted/final/corrected call-interface designs separately. The documented Linux stack premise remains 16 MiB on both architectures; the 8 MiB grouping comparison is fixture-specific. The completed external design review remains separate from pending implementation assurance. |
| 16:01–16:14 | Native/Lean design: Astra Max selected; lead regression/evidence runtime model and effort not exposed. | Call-free dispatch snapshot `1e3300b055` passes 74 existing admission tests plus five new predictive-dispatch controls at the 16 MiB stack. Three checked-precedence/grouping proof commits integrate through `fd2a6f22e9`, with focused audits up to 6,715 declarations; the package effect target separately audits 27,684. A failed selector invocation executed no tests and stays failed. A remaining malformed-group fallback, flat reader relocation, calls and final source binding remain open. [Exact scopes and runs](evidence/scalar-expression-calls-444-20261130/README.md#call-free-dispatch-and-checked-grouping--2026-11-30-16011614-utc). |
| 16:15–16:31 | Native/Lean proof design: Astra Max; producer retention and future-fixture review: GPT-6.1 Sol Extra High. Runtime settings unavailable. | Seven initial dispatch helpers pass complete native checks. Stronger classifier `5fddc06a9f` passes the combined 79-test selection. Exact scalar-flow/storage and single-pass counted-bound Lean results integrate through `fca0478318`; actual-source binding and admitted-source visible-winner induction remain open. Seven deep expression-function controls pass, with the guarded expression body substantially slower than its matched ordinary body. [Evidence and domains](evidence/scalar-expression-calls-444-20261130/README.md#typed-dispatch-and-full-helper-domains--2026-11-30-through-1631-utc). |
| 16:30–16:55 | Native contract diagnosis: Astra Max; evidence retention: GPT-6.1 Sol High. Runtime settings unavailable. | The complete relation reader on `5fddc06a9f` leaves one merged-equality assertion unproved; all seven branch equalities pass. Shared-reader relocation `67a4db6f18` builds, regenerates the catalogue byte-identically and passes all 81 selected regressions. The branch-local equality transport still needs its diagnostic and complete-helper proof. The [retained checkpoint](evidence/scalar-expression-calls-444-20261130/native-flat-reader-run-index.json) preserves the failed run separately. |
| 16:59–17:06 | Lean source/checked-call foundations: Astra Max selected. Runtime settings unavailable. | `20261130T165941-a3c0b8d6e7e4` passes the opening-run model and checked continuation with 8,899 audited declarations. `20261130T170518-64d91cb21658` passes typed occurrence lookup, written-actual permutation and conditional checked-call soundness with 6,895. The integration commits are `1012201106` and `b89d9526ec`. Concrete source/body closure and package entry-state premises remain unfinished; neither result establishes complete call admission. |
| 17:07–17:38 | Lean typed-call model design: Astra Max selected; runtime settings unavailable. | Five earlier commit-matched audit scopes plus Boolean operands and expression actuals yield seven focused audited scopes, the last with 25,382 declarations at proof commit `f507e9ac87`. Failed construction/elaboration attempts and the intermediate fuel draft retain distinct labels. Source-derived table/readability/frame inputs remain open. [Retained runs and exact source linkage](evidence/scalar-expression-calls-444-20261130/README.md#restart-evidence-reconciliation--2026-11-30-through-1758-utc). |
| 17:35–17:58 | Native contract repair: Astra Max selected; runtime telemetry unavailable. | First slot-helper candidate fails E0007. Repaired `ded2917441` passes complete `Refine_Slot_Into` (1 flow / 7 proof) and `Read_Relation_Into` (2 / 157); the intervening three-record caller probe remains experimental. The latter complete run finishes at 17:58:25 UTC. Build and 81-test rerun at this repair remain pending. [Native evidence](evidence/scalar-expression-calls-444-20261130/native-focused-467.md#slot-refinement-repair-and-final-complete-helper-success--1758-utc). |
| 17:12–17:35 external call-effects review | Fable 5.2 Max selected, applied and observed; CPU 5, read-only tools. | Completed static review of three uncompiled drafts against `67a4db6f18`; launcher elapsed 1,363.727 s, reported cost $14.5306746. [Raw report, inputs and execution records](evidence/scalar-expression-calls-444-20261130/README.md#completed-call-effects-design-review-and-lead-response) retained. The [lead response](reviews/review-scalar-call-effects-20261130.md) accepts required #462 integration obligations and retains the existing alias policy; archival does not validate an implementation. |
| 18:40–19:10 after the service restart | Native and Lean/source threads: GPT-6.2 Astra Max selected; runtime telemetry unavailable. | `257ec7797f` passes the complete scalar effect-carrier unit (43 flow / 188 proof); `08fd42dd6a` builds and passes 81 selected admission tests with calls still disabled. Six strengthened reader helper contracts pass; `Read_Many_Inputs` leaves its final model-equality assertion unproved. Seven original-source Lean closures are checked against integrated commits through `175f62b7eb`; concrete payload/declaration connection remains open. [Original attempts and retained failures](evidence/scalar-expression-calls-444-20261130/README.md#resumed-focused-checks--2026-11-30-18401910-utc). |
| 18:57–19:12 external producer review; subsequent independent assessment | Fable 5.2 Max selected, applied and observed; read-only on CPU 5. Independent assessment: GPT-6.2 Astra Max selected, runtime telemetry unavailable. | [Original report and final design disposition](reviews/review-expression-function-producer-20261130.md) retained. Adopt the smaller expression-body source constructor with existing definition/obligation proofs; do not build the proposed additional Why3 theory model. Independent source review found no new completion-premise or owner-decision requirement. Complete actual-source/schema coverage and the producer account remain mandatory within the existing explicit tool assumption; no scope or trust change is selected. |
| 19:05–19:19 initializer design | GPT-6.2 Astra Max selected; runtime telemetry unavailable. | [Contract and consumer inventory](evidence/scalar-expression-calls-444-20261130/design/initializer-intervals-463.md) handed to native and Lean owners. Preserve full raw helper domains while proving fit for reached interval cells and source-ordered snapshots. This is design work only, with implementation and validation pending. |
| 19:23–19:41 reader repair, initializer foundation and sample preparation | Native/source/initializer proof threads: GPT-6.2 Astra Max selected; runtime telemetry unavailable. Lead sample and evidence preparation under project-selected Astra Extra High. | The packed association successor repair passes all eight selected native helper contracts. Interval-cell foundation passes the complete array-bindings unit; focused Lean verifies 266 nested-call imports and 24 initializer-cell imports against integrated bytes. [Run scope and original failures](evidence/scalar-expression-calls-444-20261130/README.md#reader-repair-and-initializer-foundation--2026-11-30-19231935-utc). General initializer and expression-body syntax now build and pass bounded admission controls; their complete contracts/source closure remain open. Three Rosetta candidates and independent expected outputs are prepared; actual application validation is underway. |
| 19:41–20:07 | Native and Lean/source workers: GPT-6.2 Astra Max selected; lead runtime model/effort and whole-team cost unavailable. | Three Rosetta candidate applications pass proof/build/audit/output. Five legacy regression methods and the new package expression-function snapshot test pass. Nine complete declaration/expression-body helpers and the scalar-expression/catalogue units pass. Concrete Integer/Boolean and ordered-initializer focused audits integrate through `ec3bffbaa5`; source/entry premises and final endpoints remain open. [Exact scopes and failed attempts](evidence/scalar-expression-calls-444-20261130/README.md#initializer-expression-body-and-concrete-reader-checks--19462007-utc). |
| 20:07 onward | Native dependency/contract review: GPT-6.2 Astra Max selected. | Source-level ghost/contract edges supplement compiled call edges. The uncovered output-profile helpers will use one canonical containing-unit focus after three high-risk full-helper checks; library-report callers are reconciled separately. The native sources remain frozen at `c3983faa0e`. No complete native or Lean assurance checkpoint has begun. |
| 20:08–20:24 | Native/source/initializer workers: GPT-6.2 Astra Max selected; runtime telemetry unavailable. | Five focused source/model scopes pass through `1187245ae8`, including reached inherited relations and actual interval-cell read hulls. `Array_Values_At` and current `Read_Many_Inputs` pass their full native contracts. Lead review identifies the remaining readonly non-singleton flow-invariant update and the legacy definition/result representation boundary; workers own the corresponding concrete source and ordered-callable integration. [Original evidence and open premises](evidence/scalar-expression-calls-444-20261130/README.md#reached-flow-and-interval-cell-source-joins--through-2024-utc). |
| 20:24–20:45 | Native/source/initializer workers: GPT-6.2 Astra Max selected; runtime telemetry and whole-team cost unavailable. | Ordered declaration/callable proofs, shared text syntax/length semantics and fresh expression-body invocation checks integrate through `0960f6adb1`. The readonly interval-flow generalization and affected consumers pass a 408-module audit and integrate as `fadf6ce6be`, after local loop/body proof repairs. [Checked commits and retained failures](evidence/scalar-expression-calls-444-20261130/README.md#immutable-snapshots-text-operands-and-expression-bodies--through-2045-utc) distinguish helper results from still-open actual reader/header/package and endpoint construction. Native remains frozen; complete assurance has not started. |
| 20:45–21:40 | Native/source/initializer workers: GPT-6.2 Astra Max selected; runtime telemetry and whole-team cost unavailable. | Complete relation helper and four report consumers pass after the termination-rank repair; the 17-test frozen rerun passes after retaining the earlier input-stability failure. Original text/Boolean/source declarations and actual read-effect contract proofs integrate through `db53695a1e`. The [focused evidence](evidence/scalar-expression-calls-444-20261130/README.md#native-helper-recovery-and-source-links--through-2140-utc) names worktree versus delivery input differences. Containing-unit verification and actual-source endpoint work continue; complete assurance has not begun. |
| 21:40–22:00 | Proof workers: GPT-6.2 Astra Max selected; runtime telemetry and whole-team cost unavailable. | Native read masks now match semantic frame identities. The full scalar-package actual-source/axiom check passes 181 modules / 27,934 declarations at `ec10f10970`, preserving effects alongside the existing value projection. Interval-cell array source and expression-function dependencies pass focused audits. [Evidence and failed-repair history](evidence/scalar-expression-calls-444-20261130/README.md#full-scalar-result-source-and-package-dependencies--through-2200-utc) distinguish these results from pending relocated reader, concrete effect/entry/producer and endpoint work. Native containing-unit verification remains active; complete assurance is still outstanding. |
| 22:00–22:27 | Proof workers: GPT-6.2 Astra Max selected; runtime telemetry and whole-team cost unavailable. | Concrete read footprints and the existing nested-call evaluator now establish private-frame execution locality from earlier checked callees. Package completion/prefix and actual scalar initializer/aggregate checks pass; a combined delivery audit reconciles initializer dependency differences (315 modules / 32,470 declarations). Scalar/metadata/table reader recurrences now reflect ordinary precedence. [Focused evidence and explicit remaining joins](evidence/scalar-expression-calls-444-20261130/README.md#concrete-read-footprints-and-initializer-integration--through-2227-utc) distinguish these results from the pending complete source/producer/endpoint closure and full assurance. |
| 22:27–22:40 | Proof workers: GPT-6.2 Astra Max selected; live lead settings and whole-team cost unavailable. Read-only reviewer: Fable 5.2 Max, launcher-confirmed. | Watched-private-state coherence, relocated grouping, signed terms and interval-array atoms pass focused checks; delivered module inputs match the retained results. The complete source witness and native containing-unit run continue. A new read-effect/locality review is running on frozen `e8f58dd396`; no verdict or complete assurance is claimed. [Evidence](evidence/scalar-expression-calls-444-20261130/README.md#signedarray-reader-integration-and-review-checkpoint--2240-utc). |
| 22:40–22:55 | Proof workers: GPT-6.2 Astra Max selected; live lead settings and whole-team cost unavailable. Fable 5.2 Max review completed in 948.123 seconds. | [Review and response](reviews/review-scalar-read-locality-20261130.md): no false helper theorem found; ordinary-caller locality, watched/unwatched-mask correspondence and immutable package seeds require integration. The watched-mask repair and array source-declaration rows pass a combined delivery audit of 320 modules / 32,452 declarations. Package/source endpoint joins, native containing-unit verification and the full reader certificate continue. No feature completion is claimed. |
| 22:55–23:22 | Proof workers: GPT-6.2 Astra Max selected; live lead settings and whole-team cost unavailable. | Original array/text stores, fixed-depth reached readers, unique typed assignments and package locality integrate. The stable delivery batch passes 547 modules / 44,370 declarations, including recursive actual and expression-return obligation collection. An earlier completed build is retained as failed because the lead changed the proof inventory before audit; its warm objects were reused by the stable batch. [Evidence and remaining joins](evidence/scalar-expression-calls-444-20261130/README.md#reached-readers-initializer-stores-and-recursive-obligations--through-2322-utc). The native containing-unit and authoritative reader certificate continue; complete assurance remains outstanding. |
| 23:22–23:45 | Proof workers: GPT-6.2 Astra Max selected; live lead settings and whole-team cost unavailable. | Assignment bodies now share one original typed reading, including named-actual order and collected checks. Source-ordered initializer stores and matched package expression readers pass focused audits and integrate through `bb80ee04e9`. The admitted Main producer task is retained separately from universal assurance. [Evidence and remaining consumers](evidence/scalar-expression-calls-444-20261130/README.md#assignment-bodies-ordered-objects-and-the-main-producer-task--through-2345-utc). Native containing-unit and full reader-certificate runs continue. |
| November 30 23:45–December 1 00:45 | Proof workers: GPT-6.2 Astra Max selected; live lead settings and whole-team cost unavailable. | Original call wrappers, concrete initializer readers, per-invocation parameter/output installation and expression/procedure wrappers pass focused checks and integrate through `67dd2cdc3e`. The [dated checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#invocation-frames-and-original-call-wrappers--2026-12-01-through-0045-utc) retains the failed attempts and an interrupted high-memory fragment trial. All eight source chunks passed; aggregate certificate and native containing-unit verification continue. Ordinary statement coverage, declaration interleaving and both final endpoints remain open; complete assurance has not begun. |
| December 1 00:45–00:50 | Proof workers: GPT-6.2 Astra Max selected; live lead settings unavailable. | Delivery reconciliation passes 636 modules / 54,637 declarations after ordinary-function reduction repairs. Six production modules are committed as `14b80b5984`; original group scanning and Main type declarations integrate through `c8b3500104`. [Evidence](evidence/scalar-expression-calls-444-20261130/README.md#routine-reconciliation-at-0048-utc) records warm reuse, fragment scope and the failed prior batch. Full-file joins and complete assurance remain pending. |
| December 1 00:50–01:21 | Proof workers: GPT-6.2 Astra Max selected; live lead settings unavailable. | The authoritative eight-helper source check passes 270 modules / 108,062 declarations. Local callable observations, package completion contracts and the interleaved Main declaration walk pass focused checks and integrate through `40a91c705f`. [Evidence](evidence/scalar-expression-calls-444-20261130/README.md#authoritative-reader-source-and-routine-joins--december-1-through-0121-utc) preserves failures, cache-transfer identity and corrections distinguishing Lake jobs from audited modules. The native containing-unit and successor source runs continue; remaining statement/source/endpoint work precedes complete assurance. |
| December 1 01:21–01:44 | Existing proof workers continue at their recorded GPT-6.2 Astra Max selection; live lead settings and whole-team cost unavailable. | Source-derived array operands/storage, output payloads, sixteen routine-header contracts and Main declaration selection pass focused audits. Array statement execution/locality integrates as `30315a06a8`; both native array bodies and the output successor integrate through `725393c6c3`. The [dated evidence](evidence/scalar-expression-calls-444-20261130/README.md#original-array-operands-and-routine-headers--december-1-0138-utc) preserves the failed elaboration attempts and exact check scopes. Source-to-reading joins, output/control/procedure composition and both endpoints remain in progress; the native containing-unit and authoritative consumer checks were preserved. |
| December 1 01:44–02:00 | Existing proof workers continue at their recorded GPT-6.2 Astra Max selection; live lead settings and whole-team cost unavailable. | Checked output execution, both native array successor joins and corrected interval-valued declaration inputs integrate through `def89e36f5`. The initializer/source fragment batch passes 672 modules / 58,148 declarations; the first procedure expression-input payload passes 499 / 41,855. [Focused evidence](evidence/scalar-expression-calls-444-20261130/README.md#array-successors-valid-output-effects-and-declaration-inputs--december-1-0200-utc) preserves all failures and distinguishes the subsequent unvalidated in-out/copyback extension. Text/control/procedure joins, full initializer transport and both endpoints remain open; both long-running proof jobs continue. |
| December 1 02:00–02:15 | Existing proof workers continue at their recorded GPT-6.2 Astra Max selection; live lead settings and whole-team cost unavailable. | Authoritative consumer-source run passes 767 modules / 155,544 declarations and integrates as `2b30f5a308`; two later Boolean proof changes require final closure reconciliation. Mixed local/package procedure copyback and locality, original actual traversal and declaration fragments pass focused checks. [Evidence](evidence/scalar-expression-calls-444-20261130/README.md#complete-consumer-source-and-procedure-composition--december-1-0215-utc) distinguishes selected source assurance from the still-open whole-feature checkpoint. |
| December 1 02:15–02:36 | Existing proof workers continue at their recorded GPT-6.2 Astra Max selection; live lead settings and whole-team cost unavailable. | The stable combined loop/procedure checkpoint passes 571 modules / 47,836 declarations. Original output-update/reset flow, all primitive initializer choices and String/Image leaf recovery integrate through `f079f226a1`. The [evidence](evidence/scalar-expression-calls-444-20261130/README.md#loop-state-and-original-procedure-successors--december-1-0236-utc) retains all failed attempts, including the lead's mid-audit inventory change. Native containing-unit proof continues; source-to-program construction and complete assurance remain unfinished. |
| December 2 resume through 01:15 UTC | Continuing proof workers retain their previously recorded GPT-6.2 Astra Max selection; live runtime settings unavailable. | The failed containing-unit run's 18 unresolved sites are classified by actual solver results. Six clear through complete helper checks at the unchanged policy. [Resource diagnosis](evidence/scalar-expression-calls-444-20261130/resources-20261202/README.md) retains the owner-requested repair-first order and a proposed 4,000 MB comparison. Main function/procedure source construction and physical conditional flow integrate through `8c6297bfbf`; the combined delivery focus passes 1,063 modules / 86,391 declarations. Application loop/rank closure integrates through `d0e2cbb098` with separate worker-focused evidence. Final native contracts, invocation/source endpoints, package footprint binding and complete assurance remain outstanding. |
| December 2 01:15–03:26 | Restored proof workers retain their recorded GPT-6.2 Astra Max selection; live lead/runtime settings unavailable. A new read-only Fable 5.2 Max design assessment is running, with applied model/effort confirmed. | All 18 original native failures and affected caller checks pass at unchanged policy. Original Main execution, output-initializer discharge, package invocation and native starting domains integrate through `bbe8073bea`. The combined focused check passes 1,269 modules / 95,866 declarations; original specification/domain extraction separately passes. [Evidence, failures and remaining work](evidence/scalar-expression-calls-444-20261130/README.md#original-main-execution-and-package-domains--december-2-0326-utc). Complete source correspondence and final assurance remain open. |
| December 2 03:26–03:48 | Continuing proof workers retain their recorded Astra Max selection; live lead/runtime settings unavailable. Claude Fable 5.2 Max design review completed with applied settings verified. | Original Main/EOF execution and both package completion frame histories pass focused audits. The original package wrapper now derives final metadata typing without assuming it at entry. All repaired native helpers/callers are green at unchanged policy; full native audit `20261202T034213-27109db2e7a1` is running on CPUs 0–3, and final source-certificate work uses CPU 6. [Evidence and remaining source obligations](evidence/scalar-expression-calls-444-20261130/README.md#mixed-package-frames-and-complete-native-audit--december-2-0348-utc) retain failed attempts and the accepted reader-bridge design response. Final capability assurance remains incomplete. |
| December 2 03:48–04:00 | Continuing proof workers retain their recorded Astra Max selection; live lead/runtime settings unavailable. | Retained scalar helper source correspondence, full attribute read effects, package-local invocation and the physical expression callable successor pass the combined focused audit: 1,222 modules / 96,971 declarations. Full Main/initializer source targets are prepared, awaiting the shared certificate. The [04:00 record](evidence/scalar-expression-calls-444-20261130/README.md#retained-helper-and-physical-callable-prefix--december-2-0400-utc) retains all failed attempts, including an input-inventory change during a passing build. Native audit and final output certificate continue; complete assurance remains unfinished. |

The complete native/Lean checkpoint, actual-source integration of the call,
initializer and expression-function increments, final sample delivery and
readiness review remain outstanding.

The [expression-call capacity account](scalar-expression-calls-report-capacity.md)
closes the producer-counting work from review item C1 for the intended grammar.
Its 258,868,079-byte bound fits the existing report buffer, and three focused
arithmetic/schema tests plus an independent Astra Max review pass. The source
analyst and reviewer both selected Astra Max; live runtime telemetry remains
unavailable. The initial broader test selector's two missing-binary errors are
retained as failed. This 17:12–17:27 documentation/test round changes no native
source or report-policy allowance. Final grammar applicability and E2's
expression-function discharge argument remain outstanding.
Affected caller checks and complete scalar-reader source correspondence
also remain outstanding at the second evidence checkpoint; the four policy
helper successes above do not replace whole-unit or integrated coverage.
Selected model labels in
the new rows describe launch choices; live runtime settings were not exposed to
this documentation subthread. The external review's confirmed applied settings
are distinct from the unavailable OpenAI runtime telemetry.
The measured run durations in the evidence packet distinguish successful
checks, fixture/invocation repairs and the actual parser failure; elapsed
compiler/prover time is not a model-quality comparison.
| December 1 02:36–03:05 | Existing proof workers continue at their recorded GPT-6.2 Astra Max selection; live lead settings and whole-team cost unavailable. | Original Reject now preserves its effect and closed routines derive the required no-arguments fact. Procedure source/alias/copyback proofs compose with recursive guards and loops; the focused body audit passes 632 modules / 51,138 declarations. Physical Main declarations, original output/Character reads and loop locality integrate through `9127b3fc50`. The [dated evidence](evidence/scalar-expression-calls-444-20261130/README.md#rejection-and-recursive-procedure-composition--december-1-0305-utc) retains every failed attempt and names the remaining native source walks, routine/prefix/endpoint integration and final validation. Native containing-unit proof remains active. |
| 03:05–03:45 (Dec 1) | Existing proof assignments retained; live model/effort telemetry unavailable. | Original scalar/text statement recovery, initializer flags and exact native masks, all loop header/entry/exit cases, and the changed package-object source/local traversal pass focused checks. The [03:45 evidence checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#original-statement-and-package-initializer-joins--december-1-0345-utc) retains 25 successes and 39 failures. Complete native source walks, callable-prefix/endpoint integration and final delivery validation remain open; the native containing-unit run continues. |

| December 1, 03:45–04:27 | Continuing proof/source roles under the recorded Astra Max selection; current lead runtime settings and whole-team token/cost telemetry are not independently exposed. | Package physical readers, original declaration rows and stored installation invariants pass focused checks; the Character rejection repair preserves guards and compares only installed success fields. Ordinary control and application-tail source joins advance. The [04:27 packet](evidence/scalar-expression-calls-444-20261130/README.md#package-initializer-observations--december-1-0427-utc) retains 75 terminal attempts and their actual outcomes. Native containing-unit verification continues on frozen source; complete assurance and final delivery remain pending. |
| December 1, 04:27–04:50 | Existing proof workers report persisted GPT-6.2 Astra Max settings; root live settings and whole-team cost are unavailable. The String worker independently inspects package assembly, then owns the specification-seed bridge. | Original String/Character readers, Main object alternatives, catalogue preservation and local-frame ordinary recursion pass focused checks. Package source-order invariants and a combined four-target audit pass. The [04:50 packet](evidence/scalar-expression-calls-444-20261130/README.md#physical-text-readers-and-package-entry--december-1-0450-utc) retains all 56 terminal attempts. Specification seeds, exact local read effects, no-call global reader specializations, package-role dispatch, final endpoints and complete validation remain required delivery work. Native containing-unit proof continues. |

### December 1, 05:18 UTC continuation

The [current evidence packet](evidence/scalar-expression-calls-444-20261130/README.md#seeded-package-entry-and-complete-initializer-branches--december-1-0518-utc)
records the original specification-seed entry, exact Integer/Boolean local
initializer branches and their read footprints, plus the physical application
arm walk. The package declaration sequence, concrete callable/source assembly
and no-call package reader specialization remain in progress. A raw qualified
Boolean self-mask difference is being checked against the actual nonlocal
source domain; no reachable language defect or complete delivery is claimed.
The containing-unit native proof remains active on the unchanged Ada sources.

### December 2, 04:55 UTC continuation

The [reader and ordinary-library checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#independent-reader-contracts-and-ordinary-library--december-2-0455-utc)
records the independent physical-reader contracts, their public default-caller
bridge, the raw scalar-before-call routing repair and the constructed ordinary
package library entry. The restored proof threads retain their earlier recorded
Astra Max selection; current lead and worker runtime settings remain unreported.
The combined package-unit fold is being checked, and source interfaces that
still describe the previous reader ABI are being replaced with current
interpretations. This is partial assurance, with failures preserved separately.
All originally failing native helpers and affected callers have passed; the
complete native audit and final output certificate remain active. Complete
Lean/source and program-endpoint integration, final regression/Rosetta coverage
and independent delivery review remain required before a completion claim.

### December 2, 05:30 UTC continuation

| Work and selected settings | Result and remaining work |
| --- | --- |
| Existing proof threads continue under their previously recorded Astra Max selection; live runtime model/effort and whole-team cost remain unreported. | The original mixed package prefix, packed application program, physical Character/scalar condition records and complete current model headers pass focused checks. The package object proof now retains both its full scalar forward contract and its default/global versus catalogue-aware local return. The [05:30 packet](evidence/scalar-expression-calls-444-20261130/README.md#package-program-and-current-physical-contracts--december-2-0530-utc) retains all 17 terminal attempts, including nine failures. Ordered initialization and current source aggregates remain in progress. |
| Routine evidence and resource observations; no new model selection recorded in this continuation. | All eighteen original native failures and affected callers remain covered by focused successes at the original policy. Complete native verification and the single output certificate continue unchanged. No larger solver-memory experiment has been needed; complete assurance, final regression/Rosetta reconciliation and independent review remain required. |

### December 2, 06:03 UTC continuation

The existing proof threads retain their previously recorded Astra Max
selection; live runtime settings and whole-team cost remain unreported.
The [current reader/caller checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#current-reader-and-caller-integration--december-2-0603-utc)
records four further integrated focused proofs, a separate Boolean-object
worker success, and all sixteen terminal attempts. A text-contract excerpt
compiled but failed the input-stability guard before audit; it remains failed.
The next check freezes the complete proof inventory. Source interface migration,
ordered program initialization and the complete delivery gates remain pending.
No native source or solver policy changed in this round.

### December 2, 06:03–07:05 UTC continuation

| Work and settings | Result and remaining work |
| --- | --- |
| Continuing proof subthreads under the recorded Astra Max selection; the declaration/source-review subthread reports runtime `gpt-6.2-astra` at Max. Lead runtime model/effort and total team cost are not exposed. | The [06:50 checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#static-bound-and-reader-integration--december-2-0650-utc) retains complete-file condition worker checks, complete text-atom contracts, original call-input checks and static-bound/array declaration proofs. The frozen String worker fragment subsequently compiled; its complete managed source/audit batch is still running. No source-selector success alone completes the semantic interface. |
| Independent source-interface review by the declaration subthread, with the runtime settings above. | Found missing current bindings for `Binary_After`, several scalar forward contracts, the group-mark helpers and `Initialization_Context`, plus the old predicate interface's incompatible initials-only interpretation. Existing dynamic formals/input selectors account for several apparent inventory omissions. Repairs reuse the established reader/contract models and construct the complete current condition result; they remain in progress. |
| Failure-path correspondence repair by the control subthread. | Native `Invalid_Body` resets read/write masks, while an older application helper retained them. Correct the complete raw projection, the invalid helper and its callers; preserve full source/domain checks and distinguish failed states from accepted endpoint behavior. Native implementation and the full native run remain unchanged. |

The complete native audit continues after focused success for all eighteen
previously unresolved sites and their affected callers. The solver policy
remains 60 seconds / 1,000 MiB; no residual cap failure has required the proposed
4,000 MiB comparison. Complete combined Lean/source assurance, final applicable
regressions, Rosetta delivery reconciliation and independent final review
remain outstanding. The feature is not complete and PR #466 remains draft.


### December 2, 07:40 UTC continuation

The [source and semantic integration checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#source-and-semantic-integration--december-2-0740-utc)
retains 25 additional terminal attempts and the passing current String-source,
classifier, bounds and failed-body effect/mask checks. The existing proof
subthreads continue under their recorded Astra Max selection. The group-tail
contract review also identified its declared native `Natural` parameter bound;
the interpretation is being aligned to that physical parameter domain.
The shared source-candidate validation freezes all delivery proof inputs.
Current condition interpretation and raw-body integration, complete native and
Lean audits, final regression/Rosetta reconciliation and delivery review remain
open. No new native source or solver policy change was needed in this round.

### December 2, 08:20 UTC continuation

Existing proof threads retain their recorded Astra Max selection; live lead
settings and whole-team cost remain unreported. The
[reader-domain checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#reader-domains-and-string-interpretation--december-2-0820-utc)
records full-source group/context success, full native-domain corrections,
affected callers, read-policy excerpts and original Character operands. A new
String worker interpretation passed a preliminary managed type-check after
review added the fixed-size read-mask domain. Its fresh module/axiom audit and
entry-point integration remain pending. All previous failed attempts keep their
failed outcomes. Complete native verification continues, with three individual
Z3 memory failures discharged by Alt-Ergo on the same goals. No budget changed;
this does not complete the full native audit. PR #466 remains draft.

### December 2, 08:44 UTC continuation

The [current String/slice checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#current-string-interpretation-and-conditional-slices--december-2-0844-utc)
records the successful fresh audit of the String worker interpretation and
repaired header, complete Character comparison, and the Lean conditional-slice
restriction with its eight native regression cases. Existing proof threads
continue under the recorded Astra Max selection; live lead settings and total
team cost remain unreported. Complete source/entry integration and final
delivery validation remain required. No native behavior or solver policy
changed; the complete native audit continues and PR #466 remains draft.

### December 2, 09:52 UTC continuation

The [source and initialization checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#single-main-source-endpoint-and-ordered-package-values--december-2-0952-utc)
records the single-Main source/selector theorem, ordered packed-package values,
current static Boolean source bodies, String-prefix regression/model review and
the passing 33-check catalogue-unit proof. Existing proof subthreads retain
their recorded Astra Max selection; live lead settings and total team cost
remain unreported. The independent prefix reviewer did not author that model.

Current source facades and the complete native audit are still running within
the eight-CPU allocation. The remaining final endpoint work must use the current
original-source programs and their complete check inventories; the old package
external-tool model cannot be reused merely by substituting new literal source
checks. Full String correspondence, package-source closure, complete validation
and delivery review remain required. PR #466 remains draft and is not merge-ready.

### December 2, 10:55 UTC continuation

The [inventory and agreement checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#retained-source-inventories-and-reading-agreement--december-2-1055-utc)
retains the fresh focused successes for ordered package routine checks, current
whole-file package/Main source interfaces, Main syntax/check selection before
runtime arguments, and basic-statement reading determinacy. Worker commits are
queued while the delivery source batch remains frozen. Existing proof workers
retain their recorded Astra Max selection; root runtime settings and total team
cost remain unavailable.

The accepted [current endpoint review](reviews/review-scalar-current-endpoint-20261202/README.md)
is tracked by #470 within this delivery. Anchored control/local-routine agreement,
actual String bounds and the final current source/tool composition remain open.
The condition worker's interpreted Integer callbacks additionally require the
complete mixed-result equality with the physical flat Integer reader; the
checkpoint records its exact next focused check. These intermediate proofs do
not yet establish full semantic preservation. Native/source audits continue
unchanged under the eight-CPU allocation, with final validation and review still
required. PR #466 remains draft.

### December 2, 11:22 UTC continuation

The [selected-execution checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#selected-execution-and-actual-header-bounds--december-2-1122-utc)
retains focused evidence for fixed single/packed Main readings, the actual
header String-bound trace, canonical local length readers and the complete
ordered package/Main check inventory. Local and Main reading agreement still
depends on the anchored body proofs being finished. The full Integer-result
bridge and current relational external-tool integration also remain open.
Existing proof workers retain their recorded Astra Max selection; live lead
settings and team cost remain unavailable. Both long-running audits continue
unchanged within the eight-CPU allocation. These intermediate results do not
complete #444 or make PR #466 ready to merge.

### December 2, 12:00 UTC continuation

The [anchored-body and Integer-group checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#anchored-bodies-and-complete-integer-groups--december-2-1200-utc)
retains package/local/Main body agreement, both anchored body producers,
actual package wrapper source checks, fixed Main header-site bounds, and full
Integer calls/groups/reached-reader unfolding. The work is queued while the
delivery source batch stays frozen. Physical atom and mutual Integer/Boolean
reader correspondence, Main/local endpoint integration and the remaining
String-bound sites still need closure. Existing proof subthreads retain their
recorded Astra Max selection; live lead settings and team cost remain unknown.
Both long-running audits continue under the unchanged eight-CPU ceiling and
solver policy. These focused results do not complete #444 or make #466 ready
to merge.


### December 2, 12:27 UTC continuation

The [non-call atom and nested-actual checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#non-call-integer-atoms-and-nested-actual-bounds--december-2-1227-utc)
retains the complete non-call Integer atom proof and actual String bounds for
nested initializer arguments in both selected Main forms. Their worker commits
are integrated separately while the delivery source audit remains frozen.
The physical Integer/Boolean recursion, executable String bounds and current
single/packed source/tool endpoints are still being completed. Both long-running
audits remain active under the eight-CPU allocation and unchanged solver policy.
Proof agents retain Astra Max selection; live lead settings and team cost remain
unavailable. These focused successes do not complete #444 or authorize a merge.


### December 2, 12:57 UTC continuation

The [physical-reader and current-tool checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#physical-reader-composition-and-current-tool-endpoints--december-2-1257-utc)
retains the joint physical Integer/Boolean induction, both native sign settings,
checked scalar/text branch connections, original single/packed tool endpoints,
and initial executable String-bound results. The final relation adapter, direct
packed wrapper calls, executable control sites and authoritative facade migration
remain in progress. A combined audit runs in the isolated integration checkout;
the frozen delivery source and complete native audits also continue. Existing
proof subthreads retain Astra Max selection, the eight-CPU allocation and unchanged
solver policy. Live lead settings and team cost remain unavailable. PR #466 is
still incomplete and requires separate merge authorization.

### December 2, 13:21 UTC continuation

The [combined endpoint checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#combined-endpoint-checkpoint-and-regression-launch--december-2-1321-utc)
passed its seven-target build and fresh audit of 206,734 declarations. Further
focused checks establish the complete physical Integer/Boolean reader relation,
native packed-wrapper/tool connection and executable String-site/block bounds.
The source-selected physical family, full callee-body/return coverage and final
authoritative endpoint migration remain in progress. The corrected empty-prefix
catalogue was regenerated from a freshly built compiler, and the full regression
suite began on a frozen checkout with 873 distinct tests after removing nine
duplicate shared-bindings executions. Complete native and delivery source audits
continue. Existing proof subthreads retain Astra Max selection; live lead settings
and total cost remain unavailable. The eight-CPU allocation and original solver
limits remain unchanged. Final combined assurance, regression/Rosetta closeout
and independent delivery review are still required; no completion or merge is
claimed.


### December 2, 14:12 UTC continuation

The [packed-bound and source-policy checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#packed-execution-bounds-and-source-policy-repairs--december-2-1412-utc)
records passing packed Main operand/bound checks, the 16-test source-policy
repair, regenerated-certificate parity and focused validation of exact declaration
moves. The frozen source batch has exposed additional Boolean/Character source
comparison and recursion-depth failures, now under diagnosis; other targets and
the complete native audit remain active. Main callee inventory and final facade
assembly continue. Claude Fable 5.2 Max's physical-library review is still running.
Existing proof-agent selection remains Astra Max; live lead settings and total
cost remain unavailable. Final complete assurance, regression/Rosetta reconciliation
and delivery review are still required. No capability completion or merge is claimed.


### Native warning repair and reviewed physical domains — December 2, 15:10 UTC

The [current evidence](evidence/scalar-expression-calls-444-20261130/README.md#native-terminal-and-focused-warning-repair--december-2-1510-utc)
records the failed complete native run despite all 22,326 discharged checks,
the minimal redundant-variant removal and successful whole-helper check,
and the active warm complete refresh. Focused F1/F3 type-domain and callee
checks passed; physical single/packed endpoint assembly and final source
validation remain unfinished. Native solver limits are unchanged. Existing
proof subthreads retain Astra Max; live lead settings and whole-team cost are
unavailable. The failed source/regression attempts retain their outcomes;
no complete capability or merge readiness is claimed.

### December 2, 17:10 UTC continuation

The single-file reading now retains worker evidence for its exact declaration
path, local callees, statements and terminal reads; the application scanner
retains native flow through loop entry and exit. Their focused successes and
failed attempts are retained in the [17:10 evidence checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#selected-worker-traces-and-continued-validation--december-2-1710-utc).
The proof threads retain their selected Astra Max setting; a separate Sol High
[regression applicability review](reviews/review-scalar-regression-applicability-20261202.md)
accounts for the 873 original and 874 final test identities. Native and current
source checks remain active. Final packed consumer/tool aggregation, complete
assurance, final affected tests/Rosetta metadata and independent delivery review
remain outstanding; this is not feature completion.


### December 2, 17:58 UTC continuation

The output certificate and bridge have passed their current-source builds;
their successful objects were freshly audited and reused by the continuing
source-facade check. That check retains a known procedure-source assembly failure,
with its option-placement repair awaiting validation. The [endpoint review and
response](reviews/review-scalar-endpoints-20261202/README.md) identify required
scanner callback composition plus two smaller native-premise repairs. Three
Astra Max subthreads are implementing these without changing language membership
or solver budgets. The [evidence checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#current-source-reuse-and-endpoint-review--december-2-1758-utc)
records actual cache transfer, run outcomes and unfinished gates. Native refresh
and final source validation remain active; PR #466 is not ready to merge.

### December 2, 19:08 UTC continuation

The narrowed primitive-source leaf passed its fresh audit, and four native-domain
caller targets passed with 103,531 audited declarations. The
[checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#native-domain-callers--december-2-1908-utc)
retains these scopes and the failed declaration attempts. Statement/control,
declaration and packed-caller work continue under the existing Astra Max proof
subthreads; live lead settings and whole-team cost remain unavailable. The
complete native refresh and source checks remain active within eight CPUs.
Final scanner composition, complete assurance, affected regressions/Rosetta
reconciliation and independent delivery review are still required.

### December 2, 20:44 UTC continuation

The complete application scanner, declaration callback results and single Main
statement adapter now pass focused audits; the declaration catalogue has moved
unchanged behind a narrower import while keeping its original namespace and
public facade. The [response checkpoints](reviews/review-scalar-endpoints-20261202/README.md#complete-scanner-and-narrower-declaration-imports--2037-utc)
record exact input applicability and failed attempts. Declaration entry and
routine callers, packed consumers and concrete public endpoints remain under
repair or validation. The existing Astra Max proof subthreads continue; live
lead settings and whole-team cost are unavailable. Productive native/source
checks retain their frozen inputs and the shared eight-CPU allocation. Complete
assurance, affected regressions/Rosetta reconciliation and independent delivery
review remain required; no capability completion or merge readiness is claimed.

### December 2, 20:44–23:15 UTC continuation

Existing Astra Max proof roles completed the worker-backed single/packed
endpoints and executable scanner source leaves. The current-source migration
is integrated, with independent static inventory/domain review and focused
flat-token rendering success; its combined source assurance is still pending.
The [evidence checkpoint](evidence/scalar-expression-calls-444-20261130/README.md#complete-scanner-leaves-and-packed-endpoints--december-2-2310-utc)
retains the audits and the interrupted 44.7 GiB rendering attempt. Native and
shape runs continued under the shared eight-CPU allocation. Live lead settings
and whole-team cost remain unavailable. Prepared Rosetta metadata is integrated
unchanged; final proof-dependent regressions and independent delivery review
remain required before capability completion.

### December 3, 00:42–00:47 UTC continuation

The preserved warm Linux native audit passed all 22,324 checks, and the matching
compiler build plus five queued regression checks passed. Every solver memory
or timeout subattempt has a successful alternative on its same proof-tree
node; there is no unresolved native obligation at the original 60-second /
1,000-MiB limits. Physical static declaration headers and their Main/closed-local
callers passed focused Lean audits and are integrated. Package Integer callbacks
and their public wrapper also passed and are integrated, while the package
Boolean and constraint/subtype replacements remain under proof. The
[evidence record](evidence/scalar-expression-calls-444-20261130/README.md#native-completion-and-static-header-callers--december-3-0041-utc)
retains the complete native reports, applicability, failed attempts and later
cache-transfer receipts. Existing Astra Max proof and independent-review roles
continue; live lead settings and whole-team cost remain unavailable. The final
combined Lean/source audit, proof-dependent regression reconciliation and
independent delivery review are still required. PR #466 remains draft, with no
feature completion or merge authorization claimed.


### December 3, 01:37 UTC continuation

The package-global condition comparison, complete scalar constraint/subtype
callbacks and their public single/packed callers passed focused audits. The
public package path now installs the same physical readers and derives the
condition comparison internally. The [closeout evidence](evidence/scalar-expression-calls-444-20261130/README.md#package-condition-and-header-closeout--december-3-0136-utc)
records the exact scopes, failed attempts, eight-CPU allocations and cache
reuse. Existing proof roles were selected Astra Max; the independent regression
applicability role was selected GPT-6.1 Sol High. Live runtime settings and whole
team usage remain unavailable. The combined code is frozen for the authorized
Fable 5.2 Max proof review; the final complete Lean/source audit, 24 affected
regression checks and closing evidence review remain required. No capability
completion or merge-readiness claim is made.

### December 3, 02:38 UTC continuation

The combined Lean attempt found stale package-source pins and an initializer
proof matching the former grammar, then encountered severe host memory pressure
during overlapping dense source checks. It was interrupted with completed
objects preserved. The first repaired helper batch passed; current package
and public caller checks now use two workers with a 24 GiB per-process threshold.
The [resource and repair record](evidence/scalar-expression-calls-444-20261130/README.md#complete-attempt-source-repairs-and-memory-constraint--december-3-0238-utc)
separates proof errors, exit-137 processes and sampled RAM from the already
successful native audit. Fable 5.2 Max's scoped review is complete: its missing
Main dispatch gate and correspondence wording findings are addressed in source,
pending caller/complete validation. Independent Astra Max review covers the
current package-source migration; Sol High monitors resources. Live lead
settings and whole-team usage remain unavailable. Complete Lean/source/module
assurance, affected regressions and final delivery records remain outstanding.

### December 3, 07:12 UTC continuation

The six-target package/public source run ended in failure after 16,552.029
seconds, before its fresh axiom audit. Two closed source/contract checks reached
the configured 24 GiB kernel memory threshold; the other queued work was
preserved and all captured source/tool inputs still match the delivery tree.
The [terminal evidence](evidence/scalar-expression-calls-444-20261130/README.md#package-source-check-and-kernel-memory-limits--december-3-0712-utc)
retains the exact failures, successful builds, source applicability and sampled
resources. With two workers, the lowest sampled available RAM was 20.186 GiB;
every observed thread remained within CPUs 0–7 and no new host OOM was observed.
The routine monitor/retention role was selected GPT-6.1 Sol High; live runtime
settings and token/cost evidence are unavailable. Lead/Astra Max diagnosis is required before
repair or rerun of the same complete obligations. The reviewed audit delta and
its focused/complete gates remain pending, as do final regressions, Rosetta
promotion and delivery records. The native 22,324-check success is unchanged;
PR #466 remains draft and no capability completion is claimed.

### December 3, 15:39 UTC continuation

The complete `Expression_Step` forward contract is now checked through its
existing fragment theorem and the unique selection from the complete
reviewed file. The original package run reached its kernel memory limit
on the direct proof. Commit `dc4f3435ee` passed the complete repaired
module in `20261203T142211-e88fc58fb393` at the same 24 GiB ceiling,
followed by all six package/public callers in `20261203T153748-0fbd869f8f8d`
with 2,276 audited modules and 231,278 declarations. The complete audit
started as `20261203T153939-82d8e6363584`. PR #466 remains draft pending
the final audit, regressions and delivery records.
[Repair review](reviews/review-scalar-expression-step-transport-20261203.md)
[Linux evidence](evidence/scalar-expression-calls-444-20261130/README.md#expression_step-contract-recovery-and-package-callers-december-3-at-1539-utc)
