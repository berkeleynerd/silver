# PR #424 proof review — package state, elaboration and composition semantics

## 1. Scoped verdict

**Target:** `f6b7e22223154cb4b2c99a4d12f02b1862a630d8` (base `c13e1cd302`), frozen worktree, read-only. Nothing was run.

**Verdict:** I found no unsound admitted execution and no semantic mismatch between the native helpers and the Lean model in this dimension. The #430 and #431 repairs are real derivations and reach both endpoints. One Medium candidate (missing meaning determinacy under the package tool contract) and one Low statement-precision gap remain, plus one cross-scope question.

**Strongest confirmed claims** (read directly; kernel status taken from the retained log, see §5):

- **Full-domain routine safety, including unused routines.** `RoutineDefinition.Safe` (`PackageRoutineSafety.lean:86`) quantifies over every schema-fitting global frame and every fitting input tuple. It is derived per completion-order prefix by `phased_execution_sound` (`PackagePhasedRoutineSafety.lean:56`) and `checkSummaryLibraryFrom_sound` (`PackageSummaryLibrarySafety.lean:104`). Entries come from every native completion row (`original_entries`, `ApplicationPackageRoutineSourceEntries.lean:44`); `Form` and `checkPhased = some` are conclusions, not fields of `RoutineCode`.
- **Entry domains are declared domains.** `entryRanges` uses the schema's ranges and formal ranges. The native side agrees: `Routine_Frame` (`src/silver_output_profile.adb:9228-9238`) applies `Body_Environment` and clears `Known` on mutable Booleans before any local initializer is read.
- **Call invalidation is complete for this fact language.** `Flow` carries only path facts and Integer intervals, so `resetGlobalFlow` over callee writes plus global output targets covers everything (`shared_procedure_call_sound`, `PackageSharedCallSafety.lean:211`). Loops widen all visible globals at entry.
- **Hidden state and slot remapping are handled, not assumed.** Locals and formals compact rows natively (`Hide_Outer`, `:8180-8244`); the Lean layout keys identity on defining spans (`ApplicationPackageFrameLayout.lean:41-107`). The loop-binder case is carried by the `HiddenRanges` invariant, established at routine entry and preserved through conditions and loops (`ApplicationPackageRecursiveScope.lean:33,96`). Main's "no reset slots" follows from source positions, even with a same-spelled Main local (`ApplicationPackageMainVisibleState.lean:57,88`).
- **Function purity is derived.** `function_execution_readonly` (`ApplicationPackageRoutineFooterEffects.lean:104`) uses the native empty write mask plus inferred-effect inclusion.
- **Shared state across repeated calls.** `Applications.executeStatements` threads `globals` through atoms, arms and iterations; `statements_execution_sound` (`ApplicationSafety.lean:215`) keeps the schema invariant.

**Joins I did not examine:** the roughly 400 reader and native-body modules beneath `TailCodeAt`, `MainInventory.SourceAt`, `sourceSyntaxAt` and `main.original_assembly`; source certificates; unit packing and the shared 4,096-byte/63-operator budgets; the Lean proofs for #426/#427; all native GNATprove reports.

## 2. Claim map

| Claim | Theorem / native source | Premise status |
| --- | --- | --- |
| Every routine safe over full formal/state product | `Semantic.routines` via `package_library` (`ApplicationPackageOriginalAssurance.lean:127`) | Derived from acceptance, given `Imports` equations |
| Effects ⊆ native summary; transitive | `routine_effects` (`:28`), `checked_source_library` | Derived |
| Ordered public/private initialization (#430) | `OriginalValueAt` (`ApplicationPackageOriginalValues.lean:22`), `ordered_values` (`ApplicationPackageOriginalElaboration.lean:134,350`), `ordered_initialization` (`:493`) | Derived; the RHS witness is bound to the source span, not a free constant |
| Fold equals executable start state | `Program.source_initialized` (`ApplicationPackageOriginalToolAssurance.lean:169`) | Derived, all argument lists, arbitrary backing |
| Main String bounds through stateful calls (#431) | `statements_actual_bounds` (`ApplicationStringBoundsSafety.lean:219`), `SourceMeaning.body_bounds` (`ApplicationPackageMainStringBounds.lean:152`) | Derived; universal over fallback witness, arguments, backing bounds |
| Main runtime safety | `SourceMeaning.runtime_sound` (`ApplicationPackageOriginalAssurance.lean:386`) | Derived, but existential fallback (finding 2) |
| Alias exclusion | `Package_Call_At` (`src/…:8888-8911`); `checked_arguments_apart` | Explicit pairs consumed by the checker; implicit-state rules are native-only (qualification A) |
| Same-Bundle build and execution | `pipeline_execution` (`…ToolAssurance.lean:346`) | Trusted `ToolContract`; see finding 1 |

## 3. Candidate findings

### Finding 1 — Medium (candidate, missing join): no meaning determinacy under the package tool contract

- **Where:** `ApplicationPackageOriginalToolAssurance.lean:248-254` (`Tools`), `:262-281` (`ToolContract`), `:285-308` (`modelTools`, `model_tool_contract`).
- **What differs from the standalone endpoint:** `Current.Tools.build` takes only the source, and `Current.model_tool_contract` discharges `compilationPreserves`/`compilationRealizes` using `meaning_unique` (`Current.lean:44,256-306`). The package `build` is indexed by the Lean `Program` witness, and the model artifact is `Sigma (Program context)`, so it carries the witness.
- **Missing join:** no theorem relates two `Program` or `SourceMeaning` witnesses of one Bundle. I searched the `ApplicationPackage*` modules and found only local lemmas such as `ArgumentAt.unique`.
- **Why it matters:** `parseCompletes`, `buildCompletes` and `compilationPreserves` quantify over every witness. A real toolchain sees only the Bundle, so it can satisfy the contract only if all witnesses have equal `execute`. That determinacy is a Lean-provable semantic fact, currently folded silently into the trusted-tool premise. The consistency model no longer shows the interface is satisfiable by a source-determined artifact.
- **Status:** no counterexample; the relations are plausibly functional. Not disclosed: `docs/assurance.md:861` claims uniqueness only for standalone programs.
- **Smallest repair:** prove `∀ p q : Program context sources, p.execute = q.execute` (or meaning uniqueness), make `Tools.build` Bundle-only, and re-prove `model_tool_contract` with a source-only artifact.

### Finding 2 — Low: `RuntimeSound` and `HeaderBounds` use an existential fallback

- **Where:** `ApplicationPackageOriginalAssurance.lean:328-348` and `:362-384`.
- **Gap:** both state `∃ fallback, MainArgumentAt … ∧ ∀ arguments, …`. `Program.execution` uses `program.fallback`, and nothing identifies the two. The endpoint therefore does not formally state checked/unchecked agreement for the execution the tool contract preserves. Only `effects_valid` (`…ToolAssurance.lean:196`) is tied to the program's own witness.
- **Impact:** statement strength only. The proof works for any witness, and `BodyBounds` is already universal.
- **Smallest repair:** quantify over every `MainArgumentAt` witness as `BodyBounds` does, or add `Program.runtime_sound` using `program.argument`. Finding 1's repair would also close it.

### Docs-only qualifications

- **A. Implicit-state alias rules are not a Lean semantic conclusion.** The by-copy model does not need them; only pairwise `actualsApart` reaches the checker. The rules exist natively with denotation equations, and their adequacy against SPARK anti-aliasing rests on the documented GNATprove premise. `docs/bounded-library-packages.md:77` should be read that way.
- **B. The capture transformation is off the endpoint path.** `invokeClosed_correct` (`PackageDefinitions.lean:365`) has no consumer; the endpoint uses direct shared-state execution. `docs/bounded-library-packages.md:82-85` reads as if assurance flows through the capture model.
- **C. Module naming in the brief.** `ApplicationStatementBounds*` does not exist; the modules are `ApplicationStringBounds*`.

### Optional improvements

- `source_initialized` discards `_constantLoad`; joining it to `RoutineCode.definition`'s initializer prefix would state routine-frame constants in one theorem.
- A corollary composing `SummaryRoutinesSafeFrom` with Main's `ExecutionSound` into one whole-trace statement would make the modular argument explicit.

## 4. Prior repairs and questions

| Issue | Disposition in this dimension |
| --- | --- |
| #430 | Confirmed. Each RHS is evaluated in the store built by its predecessors; fitting is derived (`OrderedValues.Matches.fitting`); `SourceInitialized` is on both endpoints. |
| #431 | Confirmed. The bounds property follows `executeStatements` with current globals; inventory inclusion is constructed in `Program.body_bounds`. |
| #426 / #427 | Native consumption seen: `New_Name_Allowed` (`:1432`), loop binders (`:6595`, `:9100`), `Hide_Outer` (`:8194`). Lean proofs delegated. |
| #428 / #429 | Only inclusion of raw header obligations in `headerObligations` was observed; otherwise not reviewed. |

**Questions for the lead and other scopes:**

1. Is there an inhabitant of `Actual.Imports` (`ApplicationPackageOriginalSourceAssurance.lean:20`)? I found none, and both endpoints are terminal `∀ imports` theorems, so non-vacuity is not kernel-demonstrated.
2. Endpoint reviewer: please confirm or refute Finding 1 from the tool-contract side.
3. Source reviewer: are `TailCodeAt`, `MainInventory.SourceAt` and `sourceSyntaxAt` functional relations? That decides how cheap the Finding 1 repair is.

## 5. Limitations

- No kernel, prover, build, test or certificate run. "Derived" above means I read the statement and proof structure.
- **Evidence examined:** `lean-proof.log` of run `20261129T042410-aab88f744c07`. It records the audit passing over 219,642 declarations with foundations `propext`, `Classical.choice`, `Quot.sound`, and lists the modules I traced (16 spot-checked by name). A text search of `Package*`/`Application*` found no `sorry`, `axiom` or `native_decide`.
- **Evidence only cited:** native run `20261129T043024` (21,878 checks), regression and Rosetta packets, hash comparisons.
- **Native code:** I read `silver_output_profile.adb` lines 8172-9483 and compared them with the model by inspection, not through the certificates.
- Selected model Fable 5.2, CLI Max. Runtime and usage are supplied by the launcher.
