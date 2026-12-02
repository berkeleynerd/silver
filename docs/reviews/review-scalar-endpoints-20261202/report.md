# Review of the assembled #444/#470 proof chain at `6d588e1e80`

This was a read-only review: nothing was built, run or edited, and every statement about a proof term is from reading, not from Lean.

## Verdict

Partly. Both endpoints do tie one fixed worker family to the same `reading` that supplies checks, pipeline and observations, and that tie is a proved conclusion, not a per-program assumption. But the tie is site-wise agreement along an accepted reading. Acceptance and the reading itself are still computed over the canonical (model) callee tables, and no inspected theorem says the scanners evaluated with the worker family as callees return that acceptance or that reading.

I found no false statement, no hidden desired-answer premise, and no concrete conflict among the `Execution` / `NativeContracts` clauses I compared.

## Findings

### 1. Medium — acceptance and reading are model-table evaluations; workers attach only site-wise and only on accepted sources

**Where (single-file):**
- `ScalarInitializerSingleToolReading.lean:13-14`: `accepts` is defined from `physicalResults`.
- `ScalarInitializerSingleSourceAssurance.lean:18-22`: `physicalResults` evaluates the selector bodies over `(physicalForms withinWorkBudget).bind withinWorkBudget`.
- `ScalarInitializerSingleFormImports.lean:54-55`: `physicalForms budget` is the three form readers of `calls budget`.
- `ScalarInitializerSingleShell.lean:33-43`: `calls budget` is the canonical table (`nativeStep`, `BodyNative.modelCalls`, `readStatements`).

`workers` does not occur in `accepts`, `Reading`, `checks`, `observe` or `Contract`. It first appears in `reading.WorkerReads workers` (`ScalarExpressionSourceEndpoints.lean:34-59`).

**Where (packed):**
- `ScalarInitializerPackedImportModel.lean:39-72, 98`: `lib.base` is `PackedModel.base`, with model completion and Main callbacks.
- `ScalarInitializerPackedNativeCalls.lean:92-102`: `packageMain` and `packageBody` are evaluated over that base.
- `ScalarInitializerPackedContext.lean:29-31, 76-78`: the context depends on the family only through `r.static`, the specification reader built from the Integer and user workers on default frames. The condition workers are not in the context at all.

**Smallest affected claims:**
- `SourceEndpoints.single` and `.packed` (and their `Current` specializations), if read as "acceptance by the worker-interpreted compiler yields this reading".
- `docs/trusted-boundary.md:1485-1486`: "the packed compilation context carries one family of physical Integer, condition and user-call workers".

**Argument:**
- The generic form theorem covers only three slots: `scanStep`, `scanSuffix` and `formResult` (`FormEquations`, `SingleFormImports.lean:24-35`). `readers.bind` keeps every lower callee equal to `calls budget`.
- The endpoint instantiates even those three at the model (`physicalForms_equations`, via `actual_selected_compile`, `SingleSourceAssurance.lean:84-92`).
- `WorkerReads` and `PhysicalReads` exist only for a reading, so nothing relates workers to the model scanners on rejected sources.
- So `parseFaithful` and `parseCompletes` (`SingleToolAssurance.lean:15-16`, and the packed analogue) remain premises about the model `accepts`. No inspected theorem reduces them to `Execution` / `NativeContracts`.

**Side effect on conditionality:** in `single`, every conjunct except `WorkerReads` is independent of the worker premises. In `packed`, the context and the acceptance hypothesis depend on them.

**Minimal repair (proportionate):** scope the claim.
- Add two sentences to `assurance.md` and `trusted-boundary.md`: acceptance and reading are the canonical evaluation; the family agrees with it at every site of an accepted reading; rejection-side agreement is not claimed.
- Annotate or rename `physicalForms` / `physicalResults`, which are definitionally the canonical table.

**Theorem-level repair, only if the delivery intends the stronger claim:** one congruence lemma per path at the existing callback seams, by induction over the anchored `CheckedTrace … WorkerSite`. The seams are `Outer.Calls.readStatements` and the `.step` helper; `OrdinaryCalls.object/input/tail/returned`; and `ApplicationPackageMain.Calls.readDeclarations/applicationTail`. *[Inference: derivable for accepted readings because `BodyWorkerFrame` gives equality for all positions and policies at each node's incoming flow; not checked.]*

### 2. Low–Medium — `Execution.primitive` is an ungated direct model equality

**Where:** `ScalarCallPhysicalSource.lean:125-127`, consumed as `ReturnContracts.scalar` at `:186`. The structure is `PredicateNativeScalarHelpers.lean:489-503`.

**Argument:** every other `Execution` field is a body equation gated by a source check that names its helper. This field has no gate. Its `skip`, `nameAfter`, `lookup`, `readReference` and `qualifiedLookup` clauses equate worker slots directly to Lean reference functions. It is compiler-wide and program-independent, so it is not a per-program desired-answer premise, but it is model equality rather than checked-body interpretation. It is not mentioned in the boundary documents.

**Minimal repair:** an existing theorem derives exactly this structure from interpreted-source premises plus callee wiring (`Predicate.Native.scalar_primitives`, `PredicateNativeLibraries.lean:92-119`). Replace the field with those premises, or name it explicitly in `trusted-boundary.md`.

### 3. Low — residual over-quantification in the F1 domains *[partly inference]*

**Where:** `FrameDomain` in `ScalarCallConditionNativeIntegerContracts.lean`, used by `VerifiedOn` (`ScalarOutputReaderContractMeaning.lean:113-114`) and `Execution.integer` (`ScalarCallPhysicalSource.lean:113-114`).

**Argument:** for role `noUserCalls` the context `c` is constrained only by `f.execContext = c.model`. Ada `Read_Atom` consults `Exec_Context.Mask_First/Mask_After` regardless of role (`src/silver_output_profile.adb:1356-1358`), and Ada bounds those fields by subtype. The premises therefore quantify over frames no Ada caller can pass. *[Inference: the same holds for `catalog.formals` and the watch fields; harmless to consumers; no inconsistency demonstrated.]*

**Minimal repair:** add the missing subtype conjuncts (for example an unconditional name-state bound on the execution-context mask), or extend the "modeling artifact" sentence at `assurance.md:1199-1214` to cover these premises.

### 4. Low — linked review evidence is absent

`docs/assurance.md:138` and `docs/trusted-boundary.md:1492` link to `reviews/review-scalar-physical-library-20261202/README.md`. No such directory exists at this commit. I could not read F1/F3 in their original wording and assessed them from your prompt. I read `review-scalar-reader-correspondence-20261202` in addition.

**Repair:** commit the packet or fix the links.

## Former findings addressed by the inspected code

| Former finding | Status | Where |
|---|---|---|
| Syntax and checks chosen under `∀ raw` | Addressed | `SelectedBody`, `SelectedCompilation` and `Program` fix option, rows, code, checks, routines and library as fields; `Reading.unique`; `SourceAssurance.only` |
| Control flow tied only through permissive `Walk` | Addressed | Anchored trace is a deterministic step function (dispatch, guard cursor, arm/alternative cursors, join, loop entry/exit) with `Trace.unique`; `BlockAt.unique` uses only the anchored trace; `Composition` survives beside it on the same `code` |
| Package rows and checks existential | Addressed | `RoutineChain` over all history rows, including uncalled ones, threading successor tables and completed library; `UnitHistory.physical_inventory`; ordered `Reading.checks` |
| Relational tool contract and reading agreement | Addressed | `Contract` / `ToolContract` quantify over every reading; `readings_agree`; `CheckedExecution` covers every `original` reading |
| Old `Equations.expression` false or stale | Restructured, not re-pinned | `Equations.physical : ∃ reader, PhysicalEquations calls reader`; `CheckedSource` rebuilt on `outputBodyTokens` |
| F1 bounds | Addressed, bar finding 3 | Present in `Inputs.valid`, `outputDomain`, `FrameDomain`; derived at `bodyDomain`, `headerReaders`, `frame_domain`, the packed families and `PackedReaders.ofSource.defaults` |
| F1 failed/default cases and return record | Addressed | `user_returned_typed`; `effectResult` and `positionPost` match Ada `Valid_Result_Reads` and the runtime posts (`adb:1137-1142, 1247-1250, 1321-1324`); `ReaderCallsAt.validReturns` uses the worker's own record |
| F3 gates name actual helpers | Addressed, bar finding 2 | `read_user_call`, `read_scalar_in_flow`, `read_integer_expression`, `relation_model`, `primary_model`, `condition_model`, `condition_tail`, `boolean_relation_model`, `boolean_factor_model`, `expression_step`, `expression_tail`, `expression_at`, `read_atom`, `read_signed_term` |

Worker coverage (consequence 2) is a conclusion: `workerReads` and `physicalReads` are proved from a `PhysicalLibrary`. Main-local callees and cursors are indexed by the same `declarations.path` as the headers.

## Boundary assumptions that remain

- **`Execution` and `NativeContracts` for one `workers`.** No inhabitant is constructed, so joint satisfiability is unproved, as the documents state. The `tool_model` consistency theorem is per context and assumes the supplied `PackedReaders`; it claims no more.
- **Conflict search.** I compared four places and found nothing:
  - the `user` equation against the `user` contract, which is weaker than the Ada post at `adb:1200-1208`;
  - the `∀ file` quantifier in `relation` and `user`, whose right-hand sides depend on `file` only through `prefixBytes` (`Classifier:89-119`, `ReachedInputs:10-13`, `OriginalReading:159`);
  - `FrameDomain` against the Ada preconditions (Ada precondition plus subtype bounds);
  - the read-effect and cursor posts.
- **Tool contracts** (parse, generate, prove, build, execute), `OuterReaders`, `InterpretedSource units`, `WrapperStorage` and `PublicContracts`.
- **The canonical intermediate scanner tables** (finding 1) and the token certificates.

## Validation still needed

1. Focused check of both `SourceEndpoints` files. Watch three points:
   - the `rfl` in `physical`;
   - the unfolding `(readers …).physical.toPhysicalWorkers ≡ workers` inside `selected` and `single`;
   - the zeta-matching of `packed` against `SourceLibraries.execution`.

   By reading, the destructuring shapes match (`.2.2.2`, the 6-tuples).
2. Combined revalidation of every worker, scanner and packed proof on the current snapshot. Every `Checked tokens` fact feeding `actualSources` is exposed to the `Read_Counted_Bound` token change.
3. Final source facades and the complete root audit, including `ScalarExpressionCurrentSourceEndpoints` and an axiom census.
4. The `ProcedureDeclarationHighSourceCandidate` option repair.
5. The warm native refresh, the four source-policy identities, and the 874 census.
6. Re-run dependents after any repair to findings 2 or 3.

## Checked paths and limits

**Read:** all listed starting modules and their principal definitions; the Ada specifications at `adb:900-1365` and `5296-5485`; root imports; the two available reviews; the relevant document sections.

**Not read:**
- `ScalarInitializerSingleWorkerBody`
- `ScalarInitializerClosedBodyWorkers`
- `ScalarInitializerPackedExpressionRows`
- `ScalarInitializerPackedObjectWalk`
- `readings_agree_of_bodies`
- `Routine.bodyCall`
- `TailContracts.Verified`
- the string-worker contracts
- the Ada bodies of `Read_Counted_Bound` and `Read_Scalar_In_Flow` against their checks

**Not decidable by reading:** token-level `Checked` facts.

**Unverified:** whether the older root-imported `ApplicationPackageOriginalSourceAssurance` import libraries are still satisfiable by the current callbacks. `trusted-boundary.md:1473` still names it the bounded-package endpoint; one sentence saying which endpoint is authoritative for the current language would remove the ambiguity.
