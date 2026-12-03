## Final review: Silver #444/#470 at `d8e5161c27`

By statement-level reading I found no new soundness defect in the four boundaries. I found one real gap in the source-gate inventory: the gate that pins `Main_Catalog` and the `Read_Declarations` body is outside the import closure of the root and both public endpoints. This is not an assurance verdict; nothing was built or run, and the limits are at the end.

### Findings

**N1 — Low–Medium — the declaration-dispatch source gate is unreachable from the root and the endpoints**

- **Where:** `MainDispatch.actual_checked` (`proof/Silver/ScalarInitializerMainSourceChecks.lean:28`) is the only proof of `MainDispatch.Checked Silver.Source.outputBodyTokens` (`proof/Silver/ScalarInitializerMainDispatch.lean:122–134`). No file under `proof/` imports that module, and no theorem takes `MainDispatch.Checked` as a hypothesis. It is the only one of the 60 `*SourceChecks*` modules without an importer.
- **Missing implication:** `CurrentSource.actual_correspondence` (`ScalarExpressionCurrentSourceEndpoints.lean:22–23`), and so `single` and `packed`, does not entail this gate. Six of its eleven fields have no other pin: `catalogHeader`, `catalogBody`, `readBody` and the three `is` headers. The other five are pinned inside the closure (`ComposeExpressionSourceCandidate.lean:53–58,123–133`; `ComposeContractSourceCandidate.lean:42,46,54`).
- **What is exposed:** `Main_Catalog` (`src/silver_output_profile.adb:989–993`). Lean hard-codes it as `mainCatalog` (`ScalarCallSummaryExecution.lean:11–12`), which every worker-backed declaration read uses (`ScalarWorkerDeclarationCalls.lean:85`). The `Read_Declarations` body is less exposed, because its in-closure spec pin plus the GNATprove-verified postcondition `Read_Declarations'Result = Declarations_At (…)` (`adb:4142–4143`) covers it.
- **No mismatch today:** I compared `adb:989–993` and `adb:4137–4157` against `catalogTokens`, `readTokens` and `readContract` (`ScalarInitializerMainDispatch.lean:103–120`) and against `mainCatalog`. They agree.
- **Affected claims:** "source gates bind the declaration bodies to `Source.outputBodyTokens`" (`docs/reviews/review-scalar-static-headers-20261203.md:9`), and the endpoint docstring "Complete current source gates" (`ScalarExpressionCurrentSourceEndpoints.lean:16–17`).
- **Validation status:** the only recorded build of this module in the tree is run `20261202T103430-4dd011c4c1c5`, in another worktree and before this snapshot (`resumed-1055-dec2-run-index.json:488–504`). *Unverified inference:* the final public gate did not compile it, since `proof/lakefile.lean:57–58` declares `lean_lib Silver` with default roots and the two named targets do not import it.
- **Smallest repair:** import the module from `ScalarWorkerSourceChecks.lean` and carry it as a field of `WorkerSource.Sources` (for example `dispatch := MainDispatch.actual_checked`). At minimum, import it from `proof/Silver.lean`. This wires an existing gate; it adds none.

**N2 — Low — `Correspondence` holds fewer gates than its docstring says**

- **Where:** `ScalarExpressionCurrentSourceEndpoints.lean:16–20` bundles only `Predicate.SourceChecks.CheckedSource` and `WorkerSource.Interpreted`.
- **Mismatch:** the package-level gates used by the packed scanner are closed theorems in the import closure, but not conjuncts: `ApplicationPackageBodies…Current.actual_checked`, the declarations, admission and package-Main checks. `Single.SourceTools.actual_single_file_tools` returns four source-gate conjuncts that `WorkerScanner.single` discards.
- **Consequence:** auditability only. The endpoint statement does not show that the packed trees are pinned.
- **Repair:** correct the docstring, or add the conjuncts together with N1.

**N3 — Info — one statement has a non-literal denotation**

- **Where:** Ada assigns `Result.Reads := Value.Reads.State_Reads` on both branches (`adb:9950–9951,9958`). The Lean tree fixes `noReads` for non-local objects (`ScalarInitializerPackageObjectNative.lean:67–71`), and the worker callback drops reads through `.toResult`.
- **Why it holds:** the verified postcondition at `adb:9904–9905` gives empty reads on the whole precondition domain, and `PackageGlobals.Operands.integer_result` gives it for the physical worker on reached states.
- **Classification:** this leans on the documented GNATprove trust, not on the body alone. No repair needed.

**N4 — Info — `PhysicalReads` has no site field for package-global initializers or package headers**

- **Where:** `Program.Reading.PhysicalReads` (`ScalarInitializerPackedExecutionBounds.lean`).
- **Coverage instead:** complete-result scanner equality at every reached declaration (`PackageSpecification.selected_equal`, `PackageUnit.selected_equal`, `PackageGlobals.read_equal`), consumed inside `PackedApplication.analyze`.
- *Unverified inference:* I did not re-trace line by line how `Program.Reading.initialized` derives each initializer's obligations from that row metadata.

**N5 — Info — stale wording**

- `docs/trusted-boundary.md:1496–1502` still says the scanner-composition repair and combined validation "remain unfinished". That is accurate for validation and conservative for the repair.

### Central question, by boundary

**1. Native domains — no new defect found.**
- `FrameDomain` (`ScalarCallConditionNativeIntegerContracts.lean`) types context, flow, path, catalogue, formals, watch and initials for every role, including inactive no-user-call fields.
- Only context validity, flow validity and same-tables stay role-conditional, as in `Valid_Read_Inputs` and `Same_Read_Tables` (`adb:1170–1254`).
- Reversed intervals stay in the domain: `Interval.Bounded` does not order endpoints, matching `Scalars.Interval` with `Empty = (1, 0)` (`src/silver_scalars.ads:9–15`).
- Defaults derive the facts through `default_cells_contracts`; reached callers through `frame_domain`.
- Equalities are full results including zero cursors (`default_table`; `scalarRead_eq`, `ScalarWorkerStaticBounds.lean:33–41`).
- The primitive clause is gated by `ScalarPrimitives.Checked` (`ScalarCallPhysicalSource.lean:129,188`).
- Not established, by design: no inhabitant of `PhysicalSource.Execution` or `NativeContracts` exists in `proof/Silver` (grep). All three endpoints quantify over them. `CurrentTools.model_tool_contract` shows per-context tool consistency only.
- *Unverified inference:* Lean's optional path interval identifies Ada contexts that differ only in bounds while `Valid_Reachable = False` (`src/silver_path_facts.ads:32–35`). I saw no observable use of those bounds.

**2. Static headers — no new defect found.**
- Constraint, array-type, subtype and Integer-header reads use the same physical Integer worker at the actual cursors with `values := []`, `elaborating := false` and the caller's arrays (`ScalarWorkerStaticBounds.lean:47–161`; Ada `adb:2796–2841,2904–3085`).
- Array-object bounds and singleton choices pass the actual interval cells with elaboration on (`adb:3916–4105`).
- `Declaration.arm` overrides all four static arms (`ScalarWorkerDeclarationCalls.lean:74–80`), and `read_eq` compares every arm before selection, failures included.
- Hypotheses are validity facts of the reached state, not answers.
- The package object site passes empty arrays (`adb:9941–9942`), matching `PackageCompletion.constraint`. The specification uses `StaticHeaders.subtype`.

**3. Package globals — no new defect found.**
- `ConditionAgreement` is acceptance equivalence under the actual static cursor and semicolon guard, which is exactly what `adb:9976–9993` observes.
- Domain facts are re-derived at every reached declaration, including the last rejecting one (`equal_of_steps` and unit `replay`, both with `.returned` cases).
- Name freshness is derived before any initializer read, in the Ada order (`adb:9927–9928`).
- Mental tests, all consistent:
  - `((I+1))=2` routes to the scalar relation on both readers.
  - `((I+1)=2)` routes through the Boolean group.
  - Shadowed literals: `literal_unshadowed`, with the masked `booleanAtomAfter` shared by both readers.
  - Six comparisons: `fixed_comparison`.
  - Nested XOR and static-success with condition-rejection: `tail_stage` shows shared guards.
  - String and Character preemption: `string_excluded`, `character_excluded`.
- `StageAgreement.accepted` keeps both flows.
- `read_equal`, `equal_using` and `PackageCompletion.equal` preserve invalid objects and partial metadata.
- Local completion keeps catalogue-aware reads with the declaring mask.
- `PackedApplication.analyze` derives `observed_condition` internally.

**4. Whole-program chain — no new defect beyond N1 and N2.**
- Single-file: `Accepts` (`adb:9380–9489`) ↔ `singleAccepts`; `single_accepts` holds for every text; then `SelectedCompilation`, `WorkerReads` and the pipeline.
- Packed: `Analyze_Application` (`adb:10925–11054`) ↔ `analyzeBody.eval (PackedApplication.callees …)`; then `PackedOuter.analyze`, `PackedReaders.admitted` and `CheckedExecution`.
- Syntax, rows, successor tables and ordered checks are structure data fixed before runtime arguments.
- Uncalled local and package routines, initializers, output-prefix installations, bodies and returns have physical walks.
- Tool contracts keep the same bytes, reading, checks, artifact and outcomes.
- The legacy `Predicate*` bridges are imported only as retained conditional lemmas. The endpoint files do not reference them.

### Classification

- **Actual gaps:** N1; N2 (statement surface only).
- **Documented trust assumptions:**
  - GNATprove, GNAT and Alire.
  - The restricted-Ada interpretation premises.
  - `Execution`, `NativeContracts` and `ScalarPrimitives.Imports` as uninhabited premise bundles.
  - Per-context `ToolContract`.
  - `OuterReaders` and the unit interpretation.
- **Unfinished validation (as disclosed, not defects):**
  - The final combined Lean/source/axiom audit.
  - 24 regression reruns.
  - The failed original full regression stays failed.
  - The 874 inventory needs independent applicability accounting.
  - Linux only; no merge.
  - The N1 module belongs in that audit's scope.
- **Optional future work:** a default-frame Integer inhabitant (the earlier F2 recommendation); global-initializer sites in `PhysicalReads`; the N5 wording.

### Prior findings

| Prior finding | Status here |
|---|---|
| Physical-library F1a, F1b (High) | Closed by inspection: unconditional flow and metadata typing |
| Physical-library F2 (no inhabitant) | Remains, as a documented premise (`docs/assurance.md:131–138`, `docs/trusted-boundary.md:1491–1494`) |
| Physical-library F3 | Primitive clause closed; `StringExecution.step` closed (`LiteralSource.Checked` antecedent, `ScalarCallPhysicalSource.lean:101`); `Execution.user` classification not re-examined |
| Physical-library F4; endpoints 4 | Not re-examined |
| Endpoints 1 (model-table acceptance) | Closed: worker-backed scanners with complete-result equality |
| Endpoints 2, 3 | Closed by inspection |
| Follow-up `175e57e90b`: package-global initializers | Closed: `read_equal`, `selected_object`, `observed_condition`, both `selected_equal` theorems |
| Follow-up: default header reads | Closed: `StaticHeaders.*_eq`, per-arm `read_eq`, `PackageCompletion.constraint_eq` |
| Follow-up: raw execution-context excess; doc wording | Closed (`c.Typed` unconditional; `trusted-boundary.md:1485–1494`) |
| Current-endpoint design review | Closed: syntax as structure data, stored routine chain, `Reading.unique`, `readings_agree` |
| Static-headers and observer reports (2026-12-03) | Agree with my reading, except the static-headers report cites `MainDispatch.actual_checked` without noting N1 |

### Limits

- Read, Glob and Grep only. I ran no Lean, GNATprove, build or test, and I accepted proof bodies on the gates you listed.
- The review spanned a context compaction. Line numbers above were re-verified afterwards; theorem-name references without lines rest on my earlier reading.
- *Unverified inference:* the Compose pins stated over `Output.SourceShape.outputImplementation` transfer to `Silver.Source.outputBodyTokens` inside `Compose.SourceBridge.CheckedSource`. I did not re-trace that step.
- Not read: `docs/reviews/review-scalar-regression-applicability-20261203.md` and `docs/reviews/review-scalar-reader-correspondence-20261202/`.
- Reviewer: Claude Fable 5.2, Max effort as requested. Effective effort, token use and cost are not observable to me.
