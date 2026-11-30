# PR #424 proof review — original-source and end-to-end claims (specialist 1)

Target `f6b7e22223154cb4b2c99a4d12f02b1862a630d8`, base `c13e1cd302`. Static reading only; nothing was run.

## 1. Scoped verdict

**No blocker found in this dimension.** The kernel-level argument from accepted `Analyze` to the two endpoints composes as advertised, as a theorem conditional on two premise records: the `Imports` interpretation record and the `ToolContract`. Neither record is shown to be satisfiable in the way the top-level claim needs, so I raise two medium candidates on non-vacuity. I also raise one low statement-level gap and one info-level qualification. I did not demonstrate any inconsistency or unsafe admitted program.

**Strongest confirmed claims (read directly):**
- **Wrapper binding.** `analyzeBody` is bound to the certified body tokens by `decide +kernel` (`ApplicationAdmissionSourceChecks.lean:18-35`). Its evaluation equals `analyzeApplication` for arbitrary incoming locals (`ApplicationAdmissionEquations.lean:25-45`). The typed tree matches `src/silver_output_profile.adb:9597-9634` statement for statement.
- **No assumed acceptance or safety.** `Imports` (`ApplicationPackageOriginalSourceAssurance.lean:20-39`) contains no accepted program, checker result, obligation or safety field. `SourceMeaning` holds syntax only; `Checked`, `Semantic`, discharge and fragment membership are derived (`ApplicationPackageOriginalAssembly.lean:294-338, 395-417`; `ApplicationPackageOriginalAssurance.lean:210-240`).
- **No free acceptance slots.** The quantified `other` and `mainOther` records are fully overridden (`ApplicationAdmissionPackageComposition.lean:17-24`; `ApplicationPackageSourceBridge.lean:47-49`; `ApplicationPackageMainBodyComposition.lean:23-32`). Acceptance cannot depend on an unconstrained function through them.
- **Same Bundle.** `Program` is indexed by the Bundle. Natively, `Pack`'s proved postcondition recovers each original file (`src/silver_application_units.ads:89-109`), and `silver.adb` writes and re-reads all three units before proof, after proof and after build (`:523-655`).
- **Dispatch.** `Imported_Package` selects the package path only for a `with` other than `Silver_IO`/`Silver_Arguments` (`silver_output_profile.adb:9691-9700`), so no previously admitted standalone program is rerouted.

**Unexamined joins:** internals of the semantic lemmas, the per-callee source-check families, report auditors, and evidence hashes (see §4 and §5).

## 2. Claim map

| Claim | Where | Status |
|---|---|---|
| Accepted native Analyze ⇒ source witness for the same Bundle | `interpreted_accepted_meaning` (`OriginalAssembly:422-443`), `package_domains` | Derived, given `Imports` and `Representable` |
| Every routine (incl. unused), headers and Main checked; complete discharge | `package_syntax`, `package_library`, `SourceMeaning.semantic`, `checks_exact`, `checks_fragment` (`ToolAssurance:21-70`) | Derived at composition level; family internals not inspected |
| Ordered elaboration equals the executed initial state (#430) | `OrderedInitialization` (`OriginalElaboration:472-531`) → `Program.source_initialized` (`ToolAssurance:169-182`) | Derived; reaches both endpoints |
| Actual String bounds through stateful Main (#431) | `BodyBounds` (`MainStringBounds:128-191`) → `Program.body_bounds` | Derived; universal in fallback, arguments and backing store |
| Runtime soundness for every argument list | `RuntimeSound` (`OriginalAssurance:362-399`) | Derived, but for an existential fallback (F3) |
| Pipeline and specified/healthy outcome for every environment | `automatic_pipeline`, `pipeline_execution` (`ToolAssurance:330-365`) | Conditional on `ToolContract` (F2) |
| Native callee meanings, recursive reader equations, reader identities | `Imports` fields | Assumed as theorem parameters; uninstantiated (F1) |
| Generation completeness, solver completion, compilation | `ToolContract` | Documented trusted premises |
| Standalone raw scalar headers (#428) | `PredicateScalarHeaderInventory:79-138`, `Current:66-130`, `PredicateCorrespondence:34-60` | Derived |

## 3. Candidate findings

### F1 — medium (candidate, unresolved): the `Imports` premise record has no inhabitant
- **Where:** `ApplicationPackageOriginalSourceAssurance.lean:20-39`; `ApplicationPackageCompletionLibraries.lean:46-53`; `ApplicationPackageMainBodyComposition.lean:15-19`; `ApplicationPackageRecursiveReading.lean:57-68`.
- **Observation:** pattern searches found no term of type `Actual.Imports`, `ApplicationPackageCompletion.Library`, `BodyLibraries`, or any `Readers` satisfying `Equations … NativeDomain`. Leaf layers do have models (for example `ApplicationUnits.model_interpreted`, `ApplicationUnitsEquations.lean:155`); the composite does not.
- **Why it matters:** both endpoints quantify over a record that requires mutual fixpoint equations for Basic/Statement/Tail on the whole native domain, plus two reader identities. A contradictory combination would make both theorems vacuous with no kernel signal. I found no contradiction, and inhabitation looks plausible via fuel-defined model readers.
- **Docs:** `docs/assurance.md:119-120` ("the interface is inhabited") is true only of the tool contract. The standalone layer's consistency claim (`trusted-boundary.md:1486-1487`) has no package counterpart.
- **Smallest repair:** construct one `modelImports : Imports` from existing model calls. Failing that, state in `assurance.md` and `trusted-boundary.md` that package-interface consistency is not machine-checked.

### F2 — medium (candidate): `ToolContract` is satisfiable by a source-only tool only if the source reading is unique, which is not proved
- **Where:** `ApplicationPackageOriginalToolAssurance.lean:97-103` (`Program` carries data), `:248-254` (`parse`/`generate`/`build` indexed by `Program`), `:262-281` (contract quantifies over every `program`), `:285-308` (`modelTools`).
- **Derivation:** a physical build depends only on the three files. Instantiating `parseCompletes`, `buildCompletes`, `compilationRealizes` and `compilationPreserves` at two witnesses `p₁ p₂` of one admitted Bundle forces `p₁.execute env = p₂.execute env` for every `env`. `generationFaithful` likewise forces every witness's `checks` to cover the emitted checks.
- **Gap:** no uniqueness theorem exists for `Program` or `SourceMeaning`; the comment at `:194-195` says none is assumed. The standalone endpoint proves `meaning_unique` (`Current.lean:44-56`), uses a source-only `build` (`:230`) and uses uniqueness in its model contract (`:299-306`). Here `modelTools` sets `Artifact := Sigma (Program context)`, so the consistency model carries the Lean witness inside the artifact and does not exercise a source-only tool.
- **Impact:** Lean-internal coherence of the reading is folded into the "external tool" premise, beyond the documented boundary. The syntax relations I sampled (`TailCodeAt`, `BasicCodeAt`, `RoutineCode`) look functional, so I expect uniqueness holds; it is simply not derived.
- **Smallest repair:** prove `Program.execute` and `checks` are witness-independent. Alternatively restate the contract in the `Current` style with a source-only `build`, and re-prove the model contract with a source-only artifact.

### F3 — low: `RuntimeSound` and `HeaderBounds` are not bound to the program's own fallback
- **Where:** `ApplicationPackageOriginalAssurance.lean:328-348, 362-384`; `Program.execution` (`ToolAssurance:116-131`); `accepted_assurance` (`SourceAssurance:66-75`).
- **Gap:** both properties are `∃ fallback, …`, while `Program.execution` uses `program.fallback` from a separate existential elimination. `MainArgumentAt.present` hides `before`, and `argument_unique` (`ComposeDeclarations.lean:748`) needs the same `before`, so nothing equates the two.
- **Impact:** when Main uses the argument shell, `agreement` (checked = unchecked execution), `invalid_no_output` and the final-state fits (`ApplicationAtomSafety.lean:14-24`) are not stated for the execution the artifact realizes. Only `effects_valid` and `BodyBounds` are. Without an argument both fallbacks are `[]`, so the gap closes.
- **Smallest repair:** quantify both universally over `fallback`, as `BodyBounds` does; or export `Program.runtime_sound`. The full `ExecutionSound` is already derived at `ToolAssurance:214-216` and only projected to `.effects`.

### F4 — info (docs qualification): the acceptance premise uses model callee slots; the native joins are unconsumed
- **Model slots:** the wrapper is evaluated with model guards and slices (`ApplicationAdmissionExpressions.lean:80-93`) and with `readSpecification`, `readBody` and `stateValid` directly (`ApplicationAdmissionPackageComposition.lean:17-24`).
- **Unconsumed side theorems:** `specification_call`, `unit_call`, `state_guard`, `unit_guard`, `unit_slices`, `complete_guard`, `functions_guard`, `procedures_guard`, `normalization`, `charge_call` and `main_call` (`ApplicationPackageSourceBridge.lean:97-247`) are used by no endpoint. Only Main is composed at wrapper level.
- **Unused derivation:** `RecursiveSource.Definitions`/`equations` (`ApplicationPackageRecursiveSourceImports.lean:99-129`), described there as "the only outer interpretation premises", is unused. `Imports` takes the already-normalized `Equations` instead.
- **Assessment:** logically sound, because the endpoint premise is implied by the raw ones. But "accepted native Analyze" (`assurance.md:86`) is realized through the frontend-interpretation premise plus these unformalized joins, including their reached-call preconditions.
- **Optional:** add a wrapper-level theorem with imported Specification/Unit/guard slots, or say this in the docs.

## 4. Prior repairs and join list

**Disposition:**
- **#428 confirmed.** `Current.checks` includes the source inventory. `TopHeadersAt`/`CallableHeadersAt` produce exactly one header per Integer object at top level and in every local callable, unused ones included (`ApplicationPackageOriginalScalarHeaders.lean:85-154, 274-296`). Discharge and source relation reach `executable_main_correct` and `admitted_assurance`. `Classical.choose` is used only on proved existence. I saw no regression in the standalone endpoint.
- **#430 confirmed at the join.** The ordered fold seeds `Packages.initialState` and Main's entry tables; `SourceInitialized` equates it with `Program.execution` for every argument list.
- **#431 confirmed at the join.** `BodyBounds` includes origins, inventory inclusion and every fallback; it is consumed with `program.source.checks`.
- **#426/#427/#429:** I checked only that their source checks sit in `CheckedSource` (`ApplicationPackageSourceActual.lean:41-80`) and that the name exclusions prevent workspace file collisions.

**Questions for the lead and other scopes:**
1. **Semantics:** do `SummaryRoutinesSafeFrom`, `OriginalValueAt`/`ElaborationStore` and `statements_actual_bounds` carry the full domains their names imply? I checked only how they are consumed.
2. **Correspondence, reached-call preconditions:** are the preconditions of `unit_call` (`typed`, `cursor`) and `state_guard` (`ImportedTypes`) established at the wrapper's call sites?
3. **Correspondence, reader dictionaries:** `Imports` lets `completion.readers` and `main.readers` be unrelated dictionaries, and Main's `mainReaders.tail.atBodyStop` is not pinned to the model (`ApplicationPackageMainRecursiveTail.lean:12-20`), unlike the package side (`RecursiveSourceImports:66-67`). Is that asymmetry intended?
4. **Correspondence, unit boundaries:** Main is read from the pooled text at `main.first`. Does any lexical helper look backward across a unit boundary?
5. **Audit:** does the frozen tree match the recorded hash `4e82e17b…` for `ApplicationPackageOriginalSourceAssurance.lean`?
6. **Lead:** decide whether F1 and F2 need proof repair or an explicit documentation qualification before merge.

## 5. Limitations

- No kernel, prover, build or test was run.
- **Evidence examined:** only `lean-evidence.json` for `20261129T042410-aab88f744c07` (scope complete, incremental, `clean_build: false`, `axiom_audit: passed`, `kernel_recheck: null`, both endpoint modules listed). No hashes were recomputed. The native, regression and Rosetta packets are cited only.
- **Not inspected:** the roughly 450 lower package modules beyond the samples named above, the per-callee source-check families, and the report auditors.
- **F1 scope:** the "no inhabitant" result rests on pattern searches, not an exhaustive type-directed search.
- **F2 scope:** I did not exhibit two distinct witnesses; it is a missing derivation, not a counterexample.
- **Model:** Claude Fable 5.2, CLI effort Max, as selected by the owner. Runtime and usage are supplied by the launcher.
