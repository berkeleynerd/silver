# PR #424 consolidated proof review

Target `f6b7e22223154cb4b2c99a4d12f02b1862a630d8`, base `c13e1cd302a2e5b694a40e37d2ae217bb23e139f`. Static reading only (Read/Glob/Grep); nothing was run, edited, posted or merged.

## 1. Verdict

**No unsound admitted execution, false theorem or assumed acceptance/safety certificate was found. The package proof claims are supported only as conditional theorems, and the pipeline claim is not supported as the documentation words it.**

- **Supported.** The safety, discharge, initialization and bounds conclusions of `accepted_assurance` are derived from acceptance, conditional on the `Imports` premise record.
- **Not at the standalone standard.** Both premise records the endpoints quantify over lack a witness the standalone endpoint has: the tool contract needs an unproved meaning-determinacy fact (L1), and `Imports` has no machine-checked inhabitant (L2).
- **Open native candidate.** Nine admitted package names map to pinned-runtime unit files, the same collision class already demonstrated for `GNAT` (U1). It has not been executed.
- **Coverage is partial.** All four specialists completed (return code 0), but each declared partial coverage and large correspondence families were only located, not line-checked. This is not an exhaustive clean verdict.

## 2. Endpoints, premises and coverage

Both endpoints are in `proof/Silver/ApplicationPackageOriginalSourceAssurance.lean`: `Imports.accepted_assurance` (`:56-75`) and `Imports.executable_pipeline` (`:81-111`).

| Premise | Where | Status |
| --- | --- | --- |
| `imports : Imports` | `:20-39` | Assumed frontend-interpretation record; no model (L2) |
| `(locals .bundle "sources").Representable` | `ApplicationUnits.lean:41-46` | Native storage domain; matches `silver_application_units.ads:9-28` |
| `analyzeBody.eval (modelCallees …) locals` accepts | `:58-60` | Certified wrapper tree, but Specification/Unit/guard slots are already model functions (L4) |
| `ToolContract tools` (pipeline only) | `…ToolAssurance.lean:262-281` | Trusted tools, plus undisclosed determinacy (L1) |

Combined claim coverage:

| Claim family | Specialist coverage | Verified by me | Residual |
| --- | --- | --- | --- |
| Wrapper bound to actual tokens; tree equals `Analyze_Application` | Endpoint | `ApplicationAdmissionSourceChecks.lean:18-35`; line-by-line against `src/silver_output_profile.adb:9597-9634` | None found |
| Callee trees (Specification, Signature, Completion, Unit, Call, Frame) | Correspondence: located, not line-checked | `Append_Package_Formal` contract only | **Uncovered at line level** |
| `Silver_Names`, object, spelling, Boolean initializer | Correspondence: line-checked | Not repeated | — |
| Acceptance ⇒ source meaning; no assumed facts | Endpoint | `…OriginalAssembly.lean:294-443` | — |
| Full-domain routine safety, unused routines | Semantics | `PackageRoutineSafety.lean:86-91`, `PackageSummaryLibrarySafety.lean:79-124`, `src/…:9219-9395` | Lower reader modules sampled only |
| Effects, purity, call invalidation | Semantics | Statements only | Single-specialist |
| Ordered elaboration (#430) | Endpoint, Semantics | `…OriginalElaboration.lean:472-531`, `…ToolAssurance.lean:158-182` | — |
| Main String bounds (#431) | Endpoint, Semantics | `…MainStringBounds.lean:128-191` | — |
| Runtime soundness, every argument list | Endpoint, Semantics | `…OriginalAssurance.lean:362-399` | L3 |
| Complete obligations and discharge | Endpoint | `checks_exact`, `checks_fragment` (`…ToolAssurance.lean:21-70`) | Leaf tightness of #428 header relations |
| Same-Bundle pipeline | Endpoint, Semantics | `…ToolAssurance.lean` in full, `Current.lean` in full | L1 |
| Original files preserved natively | Endpoint, Evidence | `Pack` contract; `silver.adb:523-655, 704-758` | — |
| Shared 4,096-byte / 63-operator budgets | **None** | Statements in `ApplicationAdmissionBudget.lean`; shared `Remaining` at `src/…:9611-9619` | Proofs unread |
| Native completeness and report policy | Evidence | `summary.json`, `unresolved-rows.json` | Auditor internals single-specialist |
| Lean audit | Evidence, Endpoint, Semantics | Log lines 1074, 1151, 1673 of `lean-proof.log` | No hashes recomputed |

## 3. Confirmed findings

### L1 — medium: the package tool contract needs meaning determinacy, which is not proved

- **Where.** `…ToolAssurance.lean:248-254` (`parse`, `generate`, `build` indexed by a `Program` witness), `:262-281`, `:285-308` (`modelTools` uses `Artifact := Sigma (Program context)`).
- **Derivation.** A physical tool sees only the Bundle. `compilationRealizes` at witness `p₂` and `compilationPreserves` at `p₁` then force `p₁.execute env = p₂.execute env`. `generationFaithful` likewise forces emitted checks to refine a schema in every witness's `checks`.
- **Missing join.** My search of `ApplicationPackage*`, `Package*` and `Application*` found only `reading_unique` and `routineInputs_unique`. `Current.lean:44-56` proves `meaning_unique`, uses a source-only `build` (`:230`) and needs uniqueness in its model (`:299-306`).
- **Documentation.** `docs/assurance.md:114-121` says these theorems "retain the documented external-tool premises". That is inaccurate while this holds, and the model does not exercise a source-only tool.
- **What I resolved.** The fallback is determined by reading: `argumentDefaultPosition` (`ComposeAdmission.lean:42-51`) depends only on fields `addBinding` preserves plus `dynamicFirst`. The recursive syntax relations have mutually exclusive guards (`…RecursiveSyntax.lean:26-122`, `…BasicSyntax.lean:43-64`). Determinacy looks true and tractable; it is not proved and I exhibited no counterexample.
- **Impact.** `executable_pipeline` only; `accepted_assurance` has no tool contract.
- **Smallest fix.** Prove `Program.execute` and `checks` are witness-independent, make `build` Bundle-only, and re-prove `model_tool_contract` with a source-determined artifact.

### L2 — medium: no machine-checked inhabitant of `Imports`

- **Where.** `…SourceAssurance.lean:20-39`; `ApplicationPackageCompletionLibraries.lean:46-53`; `ApplicationPackageMainBodyComposition.lean:15-19`; `ApplicationPackageRecursiveReading.lean:57-68` (mutual fixpoint with `∃ fuel`).
- **Evidence.** Three independent pattern searches (two specialists and mine) found only leaf models, such as `ApplicationUnits.model_interpreted` and `PackageBindings.model_equations`. This was not a type-directed search.
- **Standard not met.** `docs/trusted-boundary.md:1486-1487` and `docs/assurance.md:1155-1156` say earlier layers' models inhabit their interfaces; there is no package counterpart and no disclosure.
- **Impact.** Non-vacuity of both endpoints is not kernel-established. I found no contradiction.
- **Smallest fix.** Construct `modelImports : Imports` from the leaf models plus well-founded model readers.

### L3 — low: `RuntimeSound` and `HeaderBounds` use an existential fallback

`…OriginalAssurance.lean:328-348, 362-384` state `∃ fallback`, while `Program.execution` uses `program.fallback`. The fallback is in fact unique (see L1), so this is statement exposure only. Fix: a short `MainArgumentAt` uniqueness lemma, or export the full `ExecutionSound` already derived at `…ToolAssurance.lean:214-216`.

### L4 — low: the acceptance premise is not composed with the native callee theorems

- `packageCalls` (`ApplicationAdmissionPackageComposition.lean:17-24`) installs model `readSpecification`, `readBody` and `stateValid`.
- `modelFunctions` (`ApplicationAdmissionExpressions.lean:80-93`) installs the model guards and slices.
- `specification_call`, `unit_call`, `state_guard` and the related theorems (`ApplicationPackageSourceBridge.lean:97-247`) have no consumer; my search confirms only `completion_call` is used.
- I checked that the theorem premises match the native preconditions at `src/…:8588-8591` and `:9397-9403`, so the informal join lies within the documented call-domain premise.
- Fix: a wrapper congruence lemma like `analyze_main_congr`, or a disclosure in `assurance.md` as was done for the named-array side facts.

### L5 — low: no regression test exercises package report-policy rejection

The `package-main` and `package-body` modes exist only in `tests/library_reports_probe.adb:54-67`; no Python test invokes them. Fix: wire the modes into the suite.

### Documentation qualifications

- `docs/trusted-boundary.md` has no package paragraph in its source-correspondence section.
- The report-policy sections still describe `main.adb`-only origins (Evidence D1).
- `invokeClosed_correct` (`PackageDefinitions.lean:365`) has no consumer, although `docs/bounded-library-packages.md:82-85` reads as if assurance flows through it.
- Implicit-state alias rules are native-only.

## 4. Unresolved questions

| Question | Status | Next smallest check |
| --- | --- | --- |
| **U1 (medium if reproduced).** Are packages named `Calendar`, `Text_IO`, `Directio`, `Ioexcept`, `Machcode`, `Sequenio`, `Unchconv`, `Unchdeal`, `Interfac` admitted and then failed in proof? | Unexecuted. `Package_Name_Allowed` (`src/…:7932-7972`) does not exclude them. `references/gnat/16.1/gcc/ada/Makefile.rtl:3224-3226` lists these files beside `gnat.ads`, and the retained `GNAT` probe shows the mechanism. Frontend classification is not vendored. If reproduced, it also falsifies the tool-completion premise for the physical tools. | Run the existing `special-name-probe.py` for the nine names |
| Does determinacy hold for all leaf relations? | Plausible, unproved | The L1 proof |
| Does any lexical helper read backward across a unit boundary? | A narrow pattern search found one backward read, at `src/…:5753`, on a `.` token that cannot start a valid unit | Targeted review of `Skip_At`, `Name_After`, `Take_Token` |
| Main's `atBodyStop` slot is not pinned to the model | Harmless generality; the theorem holds for every slot including the native one | None required |
| Target differs from accepted candidate only in Markdown | Not verifiable without Git | `git diff --stat bfe6f52743 f6b7e22223` |

## 5. Prior findings #426–#431

| Issue | Disposition |
| --- | --- |
| #426 | Confirmed by the correspondence specialist's line check of `Silver_Names`; inherited caller trees not line-checked |
| #427 | Confirmed as specified; I read the exclusion list directly. U1 is an adjacent, different name class, not a regression |
| #428 | Confirmed at composition level (standalone by the endpoint specialist; package `checks_exact` by me) |
| #429 | Confirmed; both witnesses are in `CheckedSource` (`ApplicationPackageSourceActual.lean:52, 60, 72, 80`) |
| #430 | Confirmed directly; each right-hand side is bound to its source span and evaluated in its predecessors' store |
| #431 | Confirmed directly; universal over fallback witness, arguments and backing store |

## 6. Evidence limitations

- No kernel, prover, build, test, hash or Git operation was run.
- **Examined directly:**
  - Lean run `20261129T042410-aab88f744c07`: both endpoint modules listed; 219,642 declarations; foundations `propext`, `Classical.choice`, `Quot.sound`; incremental, `kernel_recheck: null`, build phase 13.9 s.
  - Native run `20261129T043024-b45e098e3922`: 2,060 flow + 19,818 proof checks, 81 units, no unresolved rows; a 63-second warm run.
- The source-token `decide +kernel` checks therefore rest on Lake dependency tracking, and the native result on reused sessions and solver cache. Both are disclosed and within `development.md`.
- **Cited only:** regression, Rosetta and capacity records, hash comparisons, and the origin of the 2,239 seeded Z3 cache entries.
- The native and Lean runs were on commits `22ba4b539f` and `fa36cfc292`; applicability to the target rests on recorded comparisons.

## 7. Recommendation

Repair before merge.

1. **Run the U1 probe first.** A positive result changes native admission source and invalidates native and Lean evidence, so it should not be discovered after merge.
2. **Correct the documentation for L1, L2 and L4.** `assurance.md` and `trusted-boundary.md` currently claim parity with documented premises that the proofs do not yet give.
3. **Prove L1 before describing the capability as complete.** L3 follows from the same lemma. `Current.lean` states "every admitted source has one selected meaning" as a language property, and the package layer does not establish it.
4. **L2 can follow as a filed medium finding** if the owner accepts the documented interim, since it adds modules without changing existing statements.

Reviewer: Claude Fable 5.2 (`claude-fable-5-2`), effort Max as selected by the owner; this session's configuration reports maximum reasoning effort. Runtime and usage telemetry are supplied by the launcher.
