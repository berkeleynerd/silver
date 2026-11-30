# Independent design review: Silver #444 (#462, #463, #464) at `9cfb5a9553`

Read-only review; I ran nothing and edited nothing. Line numbers refer to the worktree snapshot.

## Verdict

The three core choices are sound and I would keep them: a single-owner typed reader, the Lean occurrence-key interpretation closed by a real evaluator, and the concrete-snapshot versus abstract-interval invariant. The designs are not ready to implement as written. There is one structural defect in the reader design (exponential re-reading), and several interfaces that must be fixed first. The rest is open planned work, for which I give exact evidence and the smallest repair I can see.

| ID | Severity | Class | Finding |
| --- | --- | --- | --- |
| N1 | design blocker (reader dispatch only) | defect in proposal | Existing helpers and relation alternatives re-read nested payloads; work is exponential in call depth |
| N2 | must resolve | decision plus hazards | Stack criterion (8 MiB vs documented 16 MiB) and four concrete frame hazards |
| N3 | must resolve | open, understated | Read-summary completeness is a SPARK legality requirement, not conservatism |
| N4 | must resolve | open, planned | `Pure` conflates closed Main-local routines with package routines |
| N5 | must resolve | open, planned | Callee resolution lacks mask and formal-slice hiding |
| N6 | must resolve | understated cost | "Relocation" touches 24 direct read sites plus String/Character/Image and declaration readers |
| L1 | must resolve | defect in proposal | Total `evaluate` cannot take a "rejecting" call interpretation |
| L2 | must resolve | missing interface | Call soundness must be flow-indexed; fuel induction then has no circularity |
| L3 | must resolve | overlooked | `callAssign` and a call-rooted scalar assignment give two readings of one source |
| D1 | must resolve | open, planned | Lean derives the abstract environment from concrete elaboration, and runs Integers before Booleans |
| D2 | must resolve | trap | Two theorems must not be generalised; freezing is valid only on the runtime store |
| D3 | must resolve | open, planned | Array aggregate cells store `.Lower` as the value |
| D4 | must decide | unresolved detail | Interval constants are refinable in package routines but not in Main or closed locals |
| E1 | must resolve before #464 | open, planned | Producer inventory: specific records that could break the auditor |
| E2 | must resolve before #464 | caution with evidence | Visible expression-function bodies enter caller proof contexts; authors cannot hide them |
| C1 | must resolve before #465 | missing derivation | Local call-edge bound of 819 is invalid; new bound is 1,365 |
| N7, L4, D5 | optional | simplifications | See below |

## What I inspected, and what I could not establish

**Read in full or in the relevant parts:**
- Governing documents and inputs: `AGENTS.md`, `oracle.md`, `docs/scalar-expression-calls.md`, and all five design/review inputs.
- Native: `src/silver_scalar_expressions.ads/.adb`, `src/silver_scalars.ads`, `src/silver_array_bindings.ads`, `src/silver_package_bindings.ads:10-120`.
- `src/silver_output_profile.adb`: roughly 186–385, 657–1830, 2099–2200, 2895–4965, 5200–6400, 6785–7900, 8188–8353 and 8690–9568.
- Lean: `IntegerExpressions`, `IntegerDeclarations`, `IntegerMutable`, `IntegerArraySnapshots`, `PredicateSyntax`, `ScalarCallSyntax/Checking/Execution`, `ScalarFunctionTypes/Definition/Semantics/Composition`, `BooleanFreezing`, `StringFreezing`, `PackageInitialization`.
- Docs: parts of `docs/trusted-boundary.md`, `README.md:355-398`, and the two capacity ledgers.

**Design claims I confirmed against source:**
- `Silver_Output_Profile` is the sole importer of the scalar reader.
- `Body_Context` carries no callable metadata (2920–2932).
- `State_Reads` is purely lexical (8743–8765).
- The 23,424-byte and 62,216-byte frames match the type sizes: a 585-entry `Environment` overlay at 3252, and `Package_Actual_Array` at 8827.

**Not established:**
- The retained producer sources are gzip files and unreadable with these tools. I could not check whether expression functions take the Post-claim route in `gnat2why-assumptions.adb`, or how their termination record is emitted.
- Frame sizes of a unified reader, GNATprove behaviour on the merged recursion, and certificate-extractor constraints on nested subprograms.
- Whether `xor` operand duplication doubles report records.
- Whether project policy requires `Runtime`-level postconditions on recursive helpers.
- Read only by signature or grep: `PredicateChecking`, `PredicateObligations`, `ScalarProcedureAliasing`, the `ApplicationPackage*` endpoints, native lines 2200–2650 and 6400–6780, and `language.md`.

## Q1. Common typed reader

### N1. Exponential re-reading (design blocker for dispatch; defect in proposal)

The native design says to split name resolution from payload consumption. That is necessary but not sufficient, and the call-interface design keeps `Indexed_At`, `Image_At` and the relation alternatives as they are. Three patterns in the current code multiply once a payload can contain a call.

- **Eager payload reads before cheap rejection.**
  - `Indexed_At` reads `Low` in its declarative part (839–842) before testing `Target = 0` (847–851).
  - `Boolean_Array_After` reads `Subscript` (3687–3691) before testing the array (3694–3702).
  - `Read_Primary_Into` calls `Boolean_Array_After` twice on success (4206–4207; model 3787–3788).
- **Integer-first attempt on a parenthesised relation.** `Left_Scalar` is computed unconditionally (model 3858, runtime 4393). On `(F (…) > 0)` it reads the whole nest, fails at `>`, and the Boolean path reads it again.
- **Slice-then-element.** `Value_At` (1162–1164) tries `Indexed_At` as a slice, and after failure `Character_Condition` (3905–3906, 4567–4568) reads the same index again.

Minimal witnesses, with `F : Boolean → S` and `G : S → Boolean`:

- W1: `X := F (G (F (G (F (True)))));`. Each `G` level costs three deep reads in Main: the Character alternative, the `Boolean_Array_After` test, and the real call.
- W2: `X := F ((F ((F (True) > 0)) > 0));`. Two deep reads per level; needs no arrays or Strings.
- W3: `B := S (F (S (F (True)) = 'a')) = 'a';`. Slice attempt, then element.

The variants still prove termination; the checker simply does not finish. W2 costs 8 source bytes per level, so a 320-byte expression needs about 2^40 relation reads. The wasted descents also carry `Character_Condition`'s 23 KiB overlay (3438) on the stack.

**Smallest repair:** state and prove a single-descent rule.
- (a) One `Resolve_Head` result gates every helper before any payload read. Move the eager declarative reads behind their guards.
- (b) At `(` in relation position, classify the group before descending. Use a quote- and comment-aware depth-1 token scan for a relational or Boolean operator, then the head kind. `Xor_Free_Model` (3913–3949) is the existing pattern for such a scan.
- (c) Decide slice versus element by scanning for `..` at depth 1, or read the first index once and branch.
- (d) Bind `Boolean_Array_After` once.

**Settling check:**
- A ghost lemma that the classifier never rejects an input the grammar accepts.
- Admission timing or a read counter on W1–W3 at depths 8, 16 and 32, which must not double per level.
- Do this while the reader is still call-free, so equivalence with the current `Relation_Model` is provable.

### N2. Stack budget (must resolve; one decision, four hazards)

**The criterion is inconsistent.** The call-interface design targets a "supported 8 MiB stack". The repository documents 16 MiB as the Linux setting (`README.md:359-373`). Existing loop nests already fail at 8 MiB and need up to 13.5 MiB (`docs/trusted-boundary.md:154-166`). Record which limit #462 must meet. An 8 MiB limit can only be a per-fixture criterion, as in the #461 test.

**Depth.**
- A well-formed call level costs at least 3 bytes, giving 1,365 levels.
- A malformed `F(F(F(` chain costs 2 bytes, giving about 2,000.
- At 8 MiB that is about 6.1 KiB or 4.1 KiB per level before base frames.
- The #461 review measured 2,640 bytes per Integer descent, so the malformed chain is marginal.

**Proportionate repair, with no continuation stack:**
- Pass a pending-close count and fail when the remaining bytes are fewer than the pending closers. It is O(1), needs no quote handling, and caps depth near S/3 for any input. It is simpler than the proposed lexical matched-close scan.
- Use point lookup instead of the overlay at 3252.
- Replace the unpacked 585-byte `Formal_Set` and its by-value copy (5279, 5285–5286, 5547) with a packed or signature-sized set.
- Keep Integer levels as functions returning a small record. `Read_Effect` is cheap: `State_Set` is a packed 585-bit array (`src/silver_package_bindings.ads:71`).
- If policy allows, give recursion-path helpers only `Static`-level postconditions, which removes the `___wrapped_statements` frames.

Boolean actuals allocate a `Condition_Result` per level (5262–5266). The joint worst case is about 1.5 MiB, at roughly 285 bindings and 333 levels, so it needs charging but not redesign.

By my estimate, a compact call level is cheaper per source byte than a loop nest (about 96 KiB per 29-byte loop level against about 4 KiB per 3-byte call level). If so, calls do not worsen the documented worst case at 16 MiB.

**Settling check:** disassembled frame sizes per recursive helper, plus deep valid, deep malformed, alternating Integer/Boolean and wide-binding probes at the recorded limit.

### N3. Read-summary completeness is a legality requirement (must resolve)

The design treats transitive reads as summary bookkeeping. `May_Read` must cover everything GNATprove will compute as a global input, or an admitted program fails flow analysis (SPARK RM 6.4.2).

Counterexample:

```ada
function Read_S return T is begin return S; end Read_S;
procedure Q (X : out T) is begin X := Read_S; end Q;
procedure R is begin Q (S); end R;
```

`Q` reads `S` only through a nested call in its `out` prefix. The prefix read summary at 9349 is lexical. If `Q.May_Read` misses `S`, the check at 8913–8916 passes and `R` passes `S` as an `out` actual to a routine with global input `S`.

**Repair:** as the design proposes, but make "every committed call unions the callee's `May_Read`" a postcondition of the reader. Cover local initializers (9327–9328), prefix (9349), guards (9079), loop bounds (9161–9163) and return (9389–9390).

**Check:** this program and its dead-guard and empty-loop variants must be rejected.

Separately, typed effects make `Write (Target => State, Arg => F (State => Other))` acceptable where the scanner at 5770–5773 rejects it. That is sound and matches `language.md:909-910`, but record it as a language-visible change.

### N4 and N5. Visibility and hiding (must resolve; both planned)

- **N4.** `Package_Callee` uses `Context.Pure` to permit unqualified package routines (8781–8789). Closed Main-local routines are also `Pure` (7579, 7689). Today they are safe only because they use the plain walker (7532–7533, 7637–7641). In the unified reader, a closed Main-local body in a three-unit bundle naming `Read` or `P.Read` must be rejected; require this from `Caller_Role` in the contract.
- **N5.** `Callee_At` (5594–5605) checks neither the loop-bound mask nor unavailable formals. The following must reject:
  - `for F in 1 .. F (3) loop`
  - `procedure P (F : out S; X : in S) is begin F := F (X);`
  - a local `L : S := G (1);` inside `function F (G : in S)`

  In closed-routine initializers all formals are unavailable, not only `out` ones, because locals are read before `Parameter_Frame` (7517, 7525). The call-interface text mentions only prefixes. Use one resolver with a fixed order: mask, bindings of every kind, formal slice, then callable view by role.

### N6. Blast radius of the "relocation" (must resolve; understated)

There are 24 direct `Read_Expression` sites.

- **Executable:** 3254, 3278, 3688, 5145, and through String readers 840, 864 and 1108.
- **Declaration:** 1716, 2131, 2363, the array-declaration forms at 2223–2279 and 2567–2623, and 8321.
- **Static-only:** 1496, 1500, 1593, 1595, 8125, 8132.

The String, Character and Image helpers take an overlay environment and must be re-signatured. Declaration readers need the callable catalogues and, on the three-unit path, the package metadata (9541).

Recommendations:
- Land the relocation as its own call-free step, with `No_User_Calls` agreement proved against today's results.
- Keep the Integer levels as functions, so the "function is its own model" structure of `Fold_Step` and `Tail_Model` survives.
- Use flat forward-declared subprograms (precedent 4099–4149, 6403–6436) rather than nesting in `Read_At`, unless the `--subprogram` selector and certificate extractor are confirmed to handle nested helpers.
- For same-cursor ranks, put all ghost models in a lower band than all executable readers. The merged cycle otherwise has `Read_Relation_Into` (rank 4) calling the Integer entry (rank 5).

### Confirmed, with obligations still open

- A call enters only as a primary at `Read_Atom`, so the #461 fold preserves precedence and association.
- Short-circuit flow reaches only the reached RHS (4077–4079, 4665–4682), and actuals share the incoming flow.
- `Bare_Target` (3619–3631) can never select a call, and thresholds require `Static`.
- The lexical `Xor_Free` and `Guarded_At` scans stay conservative over nested actuals.
- Precondition domains are preserved if the bindings-only branch keeps exactly `silver_scalar_expressions.ads:143-146` and static sites stay call-free.

**N7 (optional).** `Read_Counted_Bound` reads each bound twice (3277–3283). Thread the mode into one read so effects are counted once.

## Q2. Lean occurrence keys and checked closure

The existing model already ends in a real evaluator. `CallValues` (`ScalarFunctionTypes.lean:93`) is instantiated by `Environment.extend` with `definition.execute earlier` (`ScalarFunctionComposition.lean:13-16`). `ResultsFit` is proved by `compileFrom_valid`, and unused bodies by `definitions_safe` (82–95). Keys add a per-occurrence layer on top. Termination, full domains, unused bodies and obligations are provable without an oracle, subject to the following.

### L1. Total `evaluate` cannot reject (must resolve)

- `Expr.evaluate : Store → Expr → Int` (`IntegerExpressions.lean:61-73`) is total, as is `Condition.evaluate` (`PredicateSemantics.lean:26`).
- A "rejecting empty interpretation" exists only for Option-valued functions. A total evaluator must return some integer at a call leaf, which the design forbids.
- The freeze equations (`BooleanFreezing.lean:45-50`, `StringFreezing.lean:26-30`) and `Definition.execute` (`ScalarFunctionDefinition.lean:204-206`) are all stated over the total form.

**Repair:**
- Make `checkedEvaluate` with `calls : Key → Option Int` the semantics of call-bearing trees.
- State soundness as: `infer` succeeds and the store fits, therefore there is a value `v` with `checkedEvaluate = some v` and the bounds contain `v`.
- Keep the old API as the call-free fragment, with `.call` rejecting in `infer`, `Safe` and `checkedEvaluate`. Existing lemmas then gain a vacuous case and call-free importers stay untouched.

**Check:** `IntegerExpressions`, `IntegerChecks` and a call-free conservativity lemma build first; no default value appears at any endpoint.

### L2. Soundness must be flow-indexed (must resolve)

A key under an unreached RHS need not evaluate, so an unconditional "every checked key has a value" is false. For `X /= 0 and then G (100 / X)` at `X = 0`, the key for `G` has no value.

State instead: if `checkKey fuel flow key = some r`, then for every state allowed by `flow`, `evalKey fuel state key` returns a value contained in `r`. Prove it by induction on fuel, with the expression lemmas parametric in callbacks satisfying the same statement. Fuel adequacy follows from strict call-span containment. Endpoint theorems must instantiate the callbacks and quantify over no interpretation.

### L3. Two readings of one source (must resolve; overlooked)

`Statement.callAssign` and `ScalarFunctions.Assignment` (`ScalarCallSyntax.lean:28-31`, `ScalarFunctionDefinition.lean:16, 49`) already represent `X := F (…);`. A scalar assignment with a call-rooted expression would be a second reading. Retire one, or exclude call roots from the other, and prove the reading deterministic. The native twin is the call-first fallback at 6326–6343 and 8973–8984, which the design already replaces.

### Circular dependencies, before implementation

- **Module cycle:** none if the key type sits below `IntegerExpressions`.
- **Checking and semantics:** `Condition.checkBounds` needs the key checker, which needs `Actual.check`. Resolve by open recursion plus fuel; the same holds for evaluation.
- **Declarations:** the #463 fold needs the callable environment and the Boolean store. The current Integer-first projection is circular once an Integer initializer takes a Boolean actual (see D1).
- **Call-leaf cases needed:** the closed-frame predicates (`ScalarFunctionDefinition.lean:28-39`), `Expr.isStatic` (`IntegerMutable.lean:201-209`), and `hasArray`/`ReadsOnly` (`IntegerArraySnapshots.lean`).

Argument-order independence is by construction, since evaluation is a function of the state. Its real premises are that functions write nothing (native 9392) and that local frames are closed.

**L4 (optional).** `Expr.infer` has no array-read mode today (`IntegerExpressions.lean:137-155`). Mode is a membership rule; keep it in the reading relation rather than adding it to the typed fold.

## Q3. #463 snapshot versus interval invariant

The invariant is sufficient for soundness and has a working template. `PackageInitialization.checkInitializers_sound` (180–196) already proves "ranges fit state" per step, for every state, over a heterogeneous ordered list with interval locals.

### D1. Lean abstraction is computed from concrete execution (must resolve; planned)

- `Declaration.check` requires a singleton and proves `next = declaration.execute constants` (`IntegerDeclarations.lean:38-45, 60-75`).
- `Analysis.ofDeclarations` is `elaborate []` (`IntegerMutable.lean:228-231`), used in 13 files.
- `Definition.localFrame` executes all Integers, then all Booleans, with no callable environment (`ScalarFunctionDefinition.lean:121-123`). `Definition.check` likewise (130–131).

`B : Boolean := X > 0; Y : S := F (B);` cannot be modelled by that projection. The equality theorem cannot hold for a call whose result depends on input validity.

**Repair:** one shared ordered initializer fold taking the environment, modelled on `LocalInitializer`, used by Main, closed locals and package locals. The analysis comes from the abstract fold only.

### D2. Theorems that must not be generalised (must resolve)

- `Expr.freezeArrays_infer` (`IntegerArraySnapshots.lean:96-111`) has a singleton premise. Weakening it would let a store-dependent `.snapshot` enter admission.
- `Declaration.check_sound`'s equality: replace it with containment.
- `Condition.freezeIntegers` and `Operand.freezeImages` are store-parametric and stay valid as per-execution operations. They may be applied only to the runtime snapshot store, and need the call-aware evaluator from L1.

### D3. Array cells store an endpoint (must resolve; planned)

`Array_Values_Model` stores `Value.Bounds.Lower` (2136–2143), as do its executable twin and the aggregate forms. Dropping the singleton test alone would record an endpoint as a value.

The design's per-cell intervals are sound. A smaller option is a per-array "inexact" flag that makes elaborating reads return `Component_Bounds` (`silver_array_bindings.ads:173-186`). Slots are then unread placeholders, as Boolean arrays already are (2188).

### D4. Refinability asymmetry (must decide)

- Main and closed-local declarations are pinned by `Valid_Flow` equality (3066–3074) and excluded from `Bare_Target`. `Declaration_Count` is the declaration count (2965, 7530–7531, 7633–7634).
- Package routines use `Declaration_Count => 0` (9345, 9373), so interval locals are refinable there.

`N : constant Integer := F (K); if N /= 0 then Q := 100 / N;` is rejected in Main and accepted in a package routine. Both are sound. Either document the limit, or relax `Valid_Flow` to inclusion.

### D5. Consumers confirmed interval-safe (no action)

- Character index containment (855–856) and slice lengths (872–883).
- Image lengths (1122–1128) and String exactness (1813–1817).
- Loop-bound hull (9155–9158) and mutable widening (`Body_Binding`).
- The non-local singleton rule (8325).

### Selected versus unresolved

- **Selected:** per-execution ordered snapshots; full declared result interval; nonstatic call results; body widening; exact String lengths; package elaboration stays call-free; closed-local frames stay closed.
- **Unresolved:** array representation (D3); refinability (D4); Lean fold shape and where `Analysis` comes from (D1); catalogues in declaration readers (N6).

## Q4. Expression functions and capacity

Source handling is straightforward. After `is`, `(` is unambiguous. The semantic model is the existing `Definition` with empty locals and body, and its obligations are already produced by `Definition.obligations`. The 33-byte minimum keeps the `/32` entity bound; a package pair is at least 46 bytes.

### E1. Producer inventory (must resolve before #464)

Probe specifically:
- Whether a caller's claims gain a Post dependency on an expression-function callee. The auditor permits only effects and AoRTE for local callees (`docs/trusted-boundary.md:1261-1263`), and the ledger assumes the Post route is excluded (`docs/scalar-functions-report-capacity.md:40-44`).
- The `SUBPROGRAM_TERMINATION` record and its location.
- Unused-formal advisories.
- Record origins for a package-body completion (`docs/trusted-boundary.md:1305-1311`).
- The location of the result range check.

### E2. Discharge risk (must resolve before #464)

Visible expression-function bodies enter caller proof contexts. The compiler's own source needs `Hide_Info` on twenty functions for this reason (`docs/trusted-boundary.md:1000-1026`), and application authors cannot write it. The required reasoning stays interval-based, but the prover sees extra definitions.

**Probe:** deep chains of expression functions with multiplication near the bounds, used and unused, under the exact application switches. If they fail, restrict or drop the form; do not weaken the guarantee.

### C1. Capacity (must resolve before #465)

- Nested local calls cost 3 bytes each, so occurrences reach ⌊(S−1)/3⌋ = 1,365, not the 819 assumed in `docs/named-array-parameters-report-capacity.md:100-101`. At three 256-byte tokens that is 419,328 more bytes.
- The general bound is ⌊S/2⌋, since every occurrence owns a head byte and a following delimiter. The package ledger already reserves that (`docs/bounded-library-packages-report-capacity.md:157-163`).
- The hidden-write product is unaffected, because functions write nothing.
- Still to derive: disjoint two-byte reservations for nested actual conversions; the `is` reservation replacing `return`; `xor` multiplicity; and the per-edge token set once E1 is known.

## Implementation order and minimal invariants

1. Record decisions: stack limit, single-descent rule, flat versus nested helpers, Lean evaluator interface (L1), `callAssign` (L3), array cells (D3), refinability (D4).
2. Run the #464 producer probes now. They are cheap and can change scope.
3. Native, call-free: relocate and reparameterise the Integer reader with point lookup, effects and the pending-close guard. Prove agreement with today's results.
4. Native, call-free: head resolver and predictive dispatch (N1). Prove equivalence on call-free inputs.
5. Enable calls: actual reader, effects, alias checks, both walkers, prefix and return. Retire the whole-RHS routes.
6. Lean in parallel: keys, the checked fold and conservativity, table reading, fuel evaluator and L2.
7. #463: the shared ordered fold, then native relaxations and consumers.
8. #464, then the capacity re-derivation.

Invariants to hold before broad validation:
- One committed descent per cursor.
- Recursion depth bounded by pending closers.
- Bindings, mask and formals resolved before callables, with role-separated visibility.
- One incoming state for all actuals.
- Effects counted only on committed branches and including callee reads.
- Call result is the full declared interval, nonstatic, one operand.
- `No_User_Calls` agreement in both directions.
- No value flows from the concrete store into admission.

## Unresolved obligations behind the positive assessment

- Completeness of the predictive classifier and determinism of readings.
- The flow-indexed key soundness and fuel adequacy.
- The per-step fit proof for Main and closed locals.
- Measured stack at the chosen limit.
- The producer inventory and discharge evidence for expression functions.
- The re-derived report bound.
