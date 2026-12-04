# #444 expression positions and Rosetta delivery inventory

Read-only planning inventory, 2026-11-30. Sources: documentation checkout
`tmp/planning-coverage-442` at `93e8569f00` (main base `73cad42793`),
`language.md`, `oracle.md`, `docs/planning.md`, #444, current tests and retained
Rosetta task statements/assessments. No tests, proof jobs, compiler jobs, GitHub
mutations or tracked-file edits were performed. Selected setting supplied by
the lead: GPT-6.1 Sol, Extra High; live settings are not independently exposed.

## Bounded outcome

Treat #444 as typed expression composition and ordinary spelling for the
existing bounded Integer/Boolean function model. It does not authorize new
I/O, recursive calls, callable signatures, outer-value capture, additional
package forms, frame parity from #446, or larger resource bounds. The current
4096 source bytes, 64 embedded-expression operands and 63 program-wide
arithmetic/concatenation operators remain unchanged. New syntax must state how
call operands/actuals use those existing budgets, including nested calls.

The current issue explicitly names executable expression calls, ordinary
single-operator spelling, signs on names, mixed precedence, and `abs`. Main and
local initializers and expression functions need separate positive coverage or
a precise reasoned disposition/successor; an executable-only tier does not
finish the issue. Same-level chains still need the GNAT/SPARK reassociation
decision. No report-policy change follows merely from admitting precedence.

## Expression-position matrix

All rows retain the restrictions of their enclosing scope. Main permits its
existing String/Character/array/I/O operations; closed Main-local routines do
not gain them; package routines retain their bounded scalar/state model.

| Position | Current rule | #444 accounting and boundary |
| --- | --- | --- |
| Mutable scalar Integer/Boolean assignment RHS | A call is allowed only as the whole RHS; grouping around it is rejected. | Admit typed result operands under grouping, arithmetic/Boolean logic and comparisons. Keep declared-range destination checks and incoming reads of the target. |
| `if`/`elsif` condition and Boolean subexpressions | Calls excluded, including Boolean calls directly as conditions and Integer calls as comparison operands. | Cover bare/grouped Boolean calls; `not`, eager operators and short-circuit operands; both relation sides; conditions nested in every admitted branch/loop/routine scope. A Boolean call exports no predicate facts. |
| Function terminal return | Ordinary Integer expression or pure Boolean condition; no call operand. | Cover both result kinds, nested calls and mixed arithmetic. Keep one terminal return for ordinary bodies, result-domain containment, nonempty Integer result, complete unused-body checks and earlier-only visibility. |
| `Integer'Image` argument and surrounding String consumers | Scalar argument excludes calls; Image may occur in String initializer, assignment, equality/inequality and output/concatenation. | Cover the call through each admitted consumer, including qualified package calls in Main. Function results remain Integer/Boolean; no String/Character function return or implicit conversion is added. |
| Integer/Boolean array-cell assignment RHS | Ordinary scalar expression/condition, no call. | Cover typed calls on each RHS. Preserve simultaneous incoming-state index/RHS reads, range/Boolean semantics, and current array availability by scope. |
| Integer/Boolean array subscript, read or write | Scalar index grammar recursively excludes indexed array components; calls excluded. | Include safe declared-result intervals and ordinary spelling. Explicitly decide whether indexed reads inside call actuals remain forbidden by the existing recursive index restriction; do not accidentally bypass that restriction through a call. Read-only named-array actuals are also an identified interaction to disposition. |
| Fixed-bound String index for Character read/write | Full ordinary scalar expression, including currently allowed array reads; calls excluded. | Cover call operands in both read and target indexes. Preserve actual fixed bounds, nonempty index interval and incoming index/RHS reads; dynamic-length String indexing stays excluded. |
| String slice endpoints | Ordinary scalar expressions, no calls; endpoint staticness required in conditional regions. | Cover both endpoints where nonstatic endpoints are already legal. A function call remains non-Ada-static, including one with singleton declared result. Conditional-region endpoint restrictions and exact String-bound rules remain. |
| Counted-loop lower/upper bounds | Ordinary scalar expressions, no calls; constant/read-only-array component restriction applies. | Cover both bounds, `reverse`, null ranges and nested loops. Infer declared-result intervals in entry flow, capture bounds before mutable widening, and retain the binder's hiding in its own bounds. Name the interaction with array component reads nested in call actuals. No `while`, `exit`, arbitrary iterator or range expansion is added. |
| Function/procedure input actuals | Scalar Integer expression or Boolean condition; nested calls excluded. Array inputs are bare objects/formals with exact positive named-type identity. | Cover positional, named, mixed, reordered and nested scalar actuals, including earlier-only forwarding. Each actual sees the same incoming state; Boolean outcomes do not refine another actual. Writable `out`/`in out` actuals remain bare mutable scalar names; arrays remain bare read-only inputs. |
| Procedure leading `out` initialization prefix | Each RHS is an ordinary Integer expression or pure Boolean condition; function calls explicitly excluded. | This is an executable assignment position and needs explicit coverage. Every prefix RHS still uses the same pre-output frame and cannot read *any* `out` formal, including one already written. A call actual must not provide a way to read such a formal. Preserve declaration order, no intervening statements, output-range containment and full declared writable ranges at ordinary body entry. |
| Main scalar declaration initializer | Exact current-value Integer/Boolean snapshots; calls excluded. | Needs the explicit initializer value model. A call uses its complete declared result interval, not the actual argument or callee body; decide how interval-valued snapshots affect exact initial values, later reads and mutable body entry. Forward/self/cyclic calls/references remain excluded. Main declaration execution is not library-package elaboration; a qualified `P.F` here must be assessed under this model, not automatically rejected as a package elaboration call. |
| Main array aggregate component initializer | Exact Integer/Boolean snapshots, explicit positional list or singleton association; calls excluded. | Name this separately from scalar objects. Declared result intervals may conflict with the present exact-cell elaboration store. Keep existing array forms, static aggregate choices, bounds, component ranges and source-derived pool limits. Do not silently claim aggregate initializer support from the scalar-object rule. |
| Main String/Character initializer containing scalar subexpressions | Image arguments, String slice endpoints and Character indexes use scalar expressions; exact String bounds/length remain required. | Include/disposition call operands in these nested positions. In particular, a result interval can imply non-singleton Image length or slice bounds; preserving an exact String-bound model needs a stated rule. No String/Character callable signatures follow. |
| Closed Main-local function/procedure scalar local initializer | Earlier locals/literals and permitted static type metadata only; cannot read formals, outer objects or calls. | Adding a call does not authorize #446 frame expansion. Call actuals must use only currently readable initializer operands unless separately authorized. Calls with literal/earlier-local actuals still need the interval snapshot model. Formal, capture, package-value and array-formal-component reads remain separate frame limitations. |
| Package-routine scalar local initializer | Formal/captured package values are bound before locals; existing local initialization is more capable than the Main-local closed model. Calls excluded. | Cover earlier-completed package functions in this existing frame, including zero-formal functions, full state/formal domains and transitive captured reads. Preserve existing Main-local/package asymmetry until #446. |
| Package constant/private-state initializer | Existing ordered scalar package elaboration, exact initial state; callable initialization excluded. | Retain the unrelated package elaboration restriction. Do not infer callable package elaboration from calls in routine locals or Main declarations. Extra pragmas, package-body statement elaboration and new package dependency forms remain excluded. |
| Ada-static positions | Integer subtype/object/array bounds, static singleton choices and static guard thresholds require Ada-static expressions. | Ordinary operator spelling/`abs` may be useful here subject to static legality. User function calls remain nonstatic; an exact singleton declared result does not admit them in these positions. |
| Expression-function body | `function F(...) return T is (E);` is currently rejected. | Give a positive bounded design or explicit disposition. A narrow body alternative can keep current signatures, earlier-only calls, complete formal/state-domain checks and scalar return rules, with no local declarations/effects. Package-body completions versus expression functions in the package specification must be named separately; the latter would alter the existing package completion shape. |

### Cross-cutting invariants worth pinning in the matrix

- Every Integer call result has its full declared result interval even when the
  body returns a literal or the actual is a singleton. Every unused callable is
  checked over its complete declared formal/state domains. Calls are nonstatic.
- A Boolean call cannot export `N /= 0`, String length, input-validity or other
  predicate facts. Ordinary direct short-circuit guards may refine reached
  actuals; an opaque Boolean call cannot establish those guards.
- Nested actuals and named reordering cannot introduce evaluation-order
  dependence. Propagate transitive explicit and implicit state read footprints
  through nested expression calls for procedure writable-alias checking.
  Package functions remain read-only; package procedures remain statements.
- Qualified `P.F(...)` and parameterless `P.Read` in Main, and unqualified
  earlier-completed routine calls inside the package, need typed atom handling
  and normal hiding. Closed Main-local callables still cannot call/capture the
  package. Keep zero-formal Main-local functions excluded.
- `abs` and unary minus must account for Integer'First and empty intervals;
  actual result values cannot excuse unsafe declared intervals. Preserve
  independent static illegality checks and the current conservative dead-code
  rules for division, multiplication, modulo/remainder and indexes.
- Single-operator and mixed-precedence spelling need not authorize same-level
  chains. Retain the trusted-boundary/reassociation decision as unresolved
  until actual producer behavior and the application warning policy are known.

## Existing tests to extend

These are extension points, not a request to run the suite in this inventory.

| Existing test/file | Useful extension |
| --- | --- |
| `tests/test_scalar_functions.py:98` `test_calls_are_whole_scalar_assignment_rhs_only` | Convert the selected rejection matrix to position-specific success cases and retain wrong-type/unsafe-result variants. It already lists grouped calls, arithmetic, nested calls, Boolean guards, relations, Image/output, cell RHS, loop bounds, scalar initializers and returns. Add both operand orders and subscripts/slices. |
| Same file:124, :140, :148, :155 | Preserve declared result intervals, nonempty dead-code rules, same-state actuals and opaque Boolean results across every new position/nesting depth. |
| Same file:55, :195, :207, :219, :245, :288 | Expression-function syntax; recursion/forward-call rejection; initializer snapshots and closed frame; capture/effect exclusions; hiding; shared source/operator budgets. |
| `tests/test_scalar_procedures.py:67`, :103, :117, :177, :197, :282 | Split prefix call rejection from prohibited `out` reads; nested call actuals must not read prior outputs, cross-refine actuals, bypass aliases or open the initializer frame. Preserve full declared output body entry. |
| `tests/test_library_packages.py:292`, :314, :337, :353, :359, :384 | Package local capture-before-init versus calls; prefix behavior; zero-formal/qualified expression calls; recursion and unused-domain coverage; closed Main-local boundary; preserve package-state elaboration restrictions. |
| `tests/test_named_scalar_arguments.py:221`, :232, :245 | Named/reordered nested actuals use one incoming state and retain assignment-target reads, selector-label handling and binding identity. |
| `tests/test_array_parameters.py:123`, :205, :234, :290, :309 | Nested scalar calls with named-array inputs/forwarding, complete component domains, nonstatic function results, exact expression budgets, and alias/read-footprint composition. |
| `tests/test_integer_division.py:45`, :110, :120, :136, :144 | Existing all-position scalar-reader matrix is a good model for spelling/`abs`; keep snapshot/staticness, empty/static legality, keyword tokens and shared operator budgets. |
| `tests/test_integer_image.py:25`, :67, :92, :100; `tests/test_string_characters.py:62`, :77, :92, :135 | Call result interval to Image length; String initializer/assignment fit; static conditional slice endpoints; String indexes and combined leaf accounting. |
| `tests/test_scalar_guards.py:164`; `tests/test_integer_loops.py`; `tests/test_boolean_objects.py`; `tests/test_integer_arrays.py`; `tests/test_boolean_arrays.py` | Capture expression-call loop bounds before widening; retain opaque call Boolean facts; distinguish component RHS/index/aggregate initializer forms for both scalar kinds. |
| `samples/manifest.json`, `tests/test_samples.py:206` | Real application proof/build/execution with independent complete outputs for delivered Rosetta samples. Current sample-only validation does not establish universal language assurance. |

## Four faithful Rosetta delivery candidates

The first two improve existing supported mappings. The latter two are plausible
**new delivered mappings after implementation and execution**, but not algorithms
that became impossible-to-possible solely because of #444: calls can already be
staged through mutable temporaries. Do not count their old coarse `functions`
assessment as evidence of a hard current-language blocker.

1. **Tau function — improve existing mapping.** Retain `Tau(N)` for every
   `N in 1 .. 100` and the exact 100 output lines from
   `samples/rosetta_tau_function.adb`. Replace the `Value := Tau(N)` staging
   assignment with `Integer'Image(Tau(N))` in the original output expression.
   This is a direct useful Image/output composition driver with the existing
   full result domain `0 .. 100`; it gains no new supported task count.

2. **Named parameters — improve existing mapping.** Retain all four observable
   results `2, 2, 2, -2` and positional, reordered named, mixed and reversed-value
   calls from `samples/rosetta_named_parameters.adb`; call directly in Image.
   An additional safe nested named call may demonstrate composition, provided
   full declared result-to-formal containment holds (the current Difference
   `-200 .. 200` result is *not* a valid Small `-100 .. 100` actual). This is a
   real boundary test, not license to specialize the inner result from actuals.

3. **Function definition — new supported sample/assessment mapping.** The
   actual task requires a function named `multiply` with two arguments returning
   their product; it does not require Float, distinct types, conversion, grouped
   formals, a procedure or side effects. Use existing named Integer subtypes for
   both inputs (`-1000 .. 1000`) and result (`-1000000 .. 1000000`), one explicit
   `in` name per formal, ordinary `A * B` return (or the bounded expression-body
   spelling if delivered), and direct `Integer'Image(Multiply(...))`. Test
   positive, negative and zero cases with independently derived output. Its
   current coarse assessment can be rewritten to the exact fragment without
   claiming broad `functions`, `procedures` or `ranged-subtypes` support.

4. **Roots of a function — new supported sample/assessment mapping, larger
   option.** Preserve the specified polynomial `x^3 - 3*x^2 + 2*x`, chosen range
   and step, and exact-versus-approximate reporting. Use scaled Integer
   hundredths on `-1 .. 3` rather than the old assessment's thousandths/64-bit
   plan: `F(X) = X * X * X - 300 * X * X + 20000 * X` with suitable explicit
   grouping around same-level chains while that policy is unresolved. Full
   intermediate interval bounds fit signed 32-bit Integer (a broad result
   subtype such as `-40000000 .. 45000000` covers the straightforward interval
   calculation for `X in -100 .. 300`). A counted scan can call `F` directly in
   zero/sign relations and use a separate coarse grid run to demonstrate
   approximate bracketing. Avoid multiplying two broad result intervals to test
   sign changes; compare signs with Boolean relations. Derive the roots
   independently as `0, 1, 2` and verify reported brackets from the grid.
   No floating point, exponentiation, while loop, generic callback, wider
   integer type or I/O inside functions is required. This candidate needs
   detailed task/sample review before being selected; the existing assessment
   is not the design to copy.

Do **not** use Function composition as a claimed gain. Its task explicitly
requires `compose` taking two functions and producing a function; writing a
fixed `F(G(X))` wrapper does not satisfy that interface. Generics/higher-order
machinery remains excluded. Function prototype still needs forward declarations;
Short-circuit evaluation's required call trace still needs effects in routines
or its separately permitted procedural reformulation. Neither follows from
pure expression calls.

## Rosetta identifier and delivery suggestions

- Keep `scalar-functions`, `scalar-procedures`, `named-scalar-arguments` and
  `bounded-library-packages` descriptions aligned with their retained signature,
  frame and effect boundaries. Update their call-placement descriptions where
  #444 changes them.
- If a new identifier is needed to record the surface accurately,
  `scalar-expression-calls` is a precise candidate: typed Integer/Boolean
  results of current earlier-only functions, full declared result domains,
  same-state actuals and no exported predicate facts, with an explicit position
  list. Keep initializer/expression-function inclusion explicit in its wording.
- `ordinary-scalar-expressions` can name delimited single-operator spelling,
  signs on names, mixed precedence and interval-checked `abs`, explicitly
  excluding same-level chains until selected. If partial delivery is necessary,
  use precise separate identifiers such as `scalar-call-initializers` and
  `scalar-expression-functions` only for delivered, assessed uses.
- Do not mark broad `functions`, `integer-division`, `packages` or
  `ranged-subtypes` supported simply from this inventory. Review their actual
  assessed uses first or remap the delivered samples to the exact supported
  fragments. A syntactic convenience is not automatically a new task mapping.
- At delivery update `coverage.json`, the assessor's SURFACE and today's Silver
  description, affected task approach/summary/review records, render via
  `rosetta/refresh.py --render`, and reconcile stage issue fields. Retain the
  actual gained mapping count separately from sample improvements, execution
  evidence and the universal compiler/native/Lean assurance record. Scope
  exclusions identified above need scoped successor links or a deliberate
  rationale at bounded closure, not only a generic stage/umbrella reference.
