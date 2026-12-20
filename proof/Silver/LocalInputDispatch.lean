module

public import Silver.LocalInputSelection
public import Silver.ScalarExpressionCurrentSourceEndpoints
public import Silver.ApplicationPackageImportSourceChecks
public import Silver.ApplicationPackageModelImportsLibraries

@[expose] public section

namespace Silver.LocalInput.Scanner
open ScalarFunctions.Initializers ScalarFunctions.Initializers.MainPhysical
open ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached

variable {text : Source}

/-- Even reaching the end of the physical form requires a successful first
context step. The dot after Silver_IO rejects that step in both forms. -/
private theorem Prefix.rejectsForm (h : Prefix text) {budget form}
    (accepted : (Single.formResult budget text form).state.position ≠ 0) : False := by
  have route := (Single.acceptedForm accepted).2.2.2
  have positive := route ▸ accepted
  rw [Single.tokens] at positive
  have first := Single.origin ((Single.consume positive) ▸ positive)
  have entered := congrArg (Single.update Predicate.initialScan) (Single.context budget text form)
  change (Single.update Predicate.initialScan
    (Single.parserStep budget text form .contextClauses Compose.initialState)).state.position ≠ 0 at first
  rw [entered] at first
  change Names.contextAfter text form.hasArguments ≠ 0 at first
  exact first (h.noContext _)

theorem Prefix.noOutput (h : Prefix text) : (Single.physicalResults text).accepts = false := by
  apply Bool.eq_false_iff.mpr
  intro admitted
  obtain ⟨reading, _⟩ := Single.admitted_execution admitted
  exact h.rejectsForm reading.selection.accepted

/-- The worker-backed single-file selector tests the null profile and then
the public output selector. Both receive the same original Main bytes. -/
theorem Prefix.noOrdinary (h : Prefix text) (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers) :
    WorkerScanner.singleAccepts workers text = false := by
  have same := WorkerScanner.single_accepts (CurrentSource.readers workers execution contracts).physical text
  apply same.trans
  simp only [Single.SourceTools.accepts, h.noNull, Bool.false_eq_true, ↓reduceIte, h.noOutput]

/-- The native Imported_Package tree returns the empty name for every
interpreted callee library, sufficient loop budget and incoming store. -/
theorem Prefix.noSiblingWith (h : Prefix text) (imports : ApplicationPackageImports.Imports)
    (outputCalls : Output.Calls) (output : Output.PrimitiveCalls)
    (sourceMeaning : Output.Expressions.PrimitiveInterpretation outputCalls output)
    {fuel : Nat} (enough : text.length + 2 ≤ fuel) (prior : ApplicationNative.Locals) :
    ApplicationPackageImport.Native.execute (ApplicationPackageImport.importedCalls imports output)
      fuel prior text = some [] :=
  (ApplicationPackageImport.SourceChecks.checked_execution imports outputCalls output sourceMeaning
    text fuel enough prior).2.1.trans (h.noPackage enough)

/-- The concrete lexical, package and normalizer interpretations supply
all discovery calls. There is no assumption about the returned name. -/
theorem Prefix.noSibling (h : Prefix text) (prior : ApplicationNative.Locals) :
    ApplicationPackageImport.Native.execute
      (ApplicationPackageImport.importedCalls ApplicationPackageOriginal.Actual.ModelLibraries.shared
        Output.Expressions.modelPrimitives) (text.length + 2) prior text = some [] :=
  h.noSiblingWith _ _ _ Output.Expressions.model_interpreted.primitive (Nat.le_refl _) prior

/-- Keep the source checks with the two dispatch decisions at the same
worker interpretation and the source-derived discovery budget. -/
theorem Prefix.checkedDispatch (h : Prefix text) (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers) :
    CurrentSource.SingleSourceChecks ∧
    CurrentSource.Correspondence (CurrentSource.readers workers execution contracts).physical ∧
    ApplicationPackageImport.SourceChecks.CheckedSource ∧
    WorkerScanner.singleAccepts workers text = false ∧
    ∀ prior, ApplicationPackageImport.Native.execute
      (ApplicationPackageImport.importedCalls ApplicationPackageOriginal.Actual.ModelLibraries.shared
        Output.Expressions.modelPrimitives) (text.length + 2) prior text = some [] :=
  ⟨CurrentSource.single_source_checks, CurrentSource.actual_correspondence _,
    ApplicationPackageImport.SourceChecks.checked_source, h.noOrdinary workers execution contracts, h.noSibling⟩

end Silver.LocalInput.Scanner
