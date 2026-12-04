module

public import Silver.ScalarExpressionSourceEndpoints
public import Silver.ScalarWorkerSourceChecks
public import Silver.ApplicationPackageSourceActual

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.CurrentSource
open Compose Occurrence.Mixed ConditionNative ConditionNative.Reached MainPhysical

abbrev readers := SourceEndpoints.readers PhysicalSource.actualSources
abbrev physical := SourceEndpoints.physical PhysicalSource.actualSources
abbrev libraries := SourceEndpoints.libraries PhysicalSource.actualSources

/-- The predicate source checks and the scanner interpretation constructed
for the physical library used by the public program selector. -/
structure Correspondence (lib : PhysicalLibrary) : Prop where
  complete : Predicate.SourceChecks.CheckedSource
  scanners : WorkerSource.Interpreted Silver.Source.outputBodyTokens lib

theorem actual_correspondence (lib : PhysicalLibrary) : Correspondence lib :=
  ⟨Predicate.SourceChecks.actualSource, WorkerSource.actual_interpreted lib⟩

/-- The single-file endpoints expose the physical Output_Profile selector
body, specification, and routine metadata checks alongside the checked source
of the profile recognizer and the native Integer scalar specification. -/
def SingleSourceChecks : Prop :=
  Single.Checked Silver.Source.outputBodyTokens ∧ Single.SpecChecked Silver.Source.outputSpecTokens ∧
  Single.MetadataChecked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens ∧
  Silver.SourceBridge.CheckedSource ∧ Silver.Integer.NativeSourceChecks.CheckedSource

theorem single_source_checks : SingleSourceChecks :=
  ⟨Single.actual_checked, Single.actual_spec_checked, Single.actual_metadata_checked,
    Silver.SourceBridge.checked_source, Silver.Integer.NativeSourceChecks.checked_source⟩

variable (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)

/-- The source-bound public selector retains its original compilation and
the worker-backed declaration/body readings for that very compilation. -/
theorem selected {text result}
    (wrappers : Single.PublicContracts ((WorkerScanner.singleFormCalls workers).outer withinWorkBudget) text result)
    (accepted : result.accepts = true) :
    SingleSourceChecks ∧ Correspondence (readers workers execution contracts).physical ∧
    ∃ reading : Single.SelectedCompilation withinWorkBudget text result,
      reading.SourceAssurance ∧ reading.WorkerReads workers :=
  ⟨single_source_checks, actual_correspondence _, SourceEndpoints.selected PhysicalSource.actualSources workers execution contracts wrappers accepted⟩

/-- The constructed source interpretation accompanies the complete single-file
pipeline and observable outcomes; it is not a user-supplied agreement premise. -/
theorem single {Artifact : Type} {tools : OriginalSourceTools.Operations Source Artifact}
    (toolContract : Single.SourceTools.Contract tools) {text : Source}
    (accepted : WorkerScanner.singleAccepts workers text = true) :
    SingleSourceChecks ∧ Correspondence (readers workers execution contracts).physical ∧
    ∃ (reading : Single.SourceTools.Reading text) (artifact : Artifact) (steps : Nat),
      reading.SourceAssurance ∧ reading.WorkerReads workers ∧
      Single.SourceTools.Pipeline tools text artifact steps ∧
      ∀ env, tools.execute artifact env (reading.observe env) ∧
        (∀ result, tools.execute artifact env result → result = reading.observe env ∧
          Sequence.TraceOutcome env.output 0 (reading.effects env.arguments) result) ∧
        (env.Healthy → tools.execute artifact env
          ⟨Sequence.expectedEffectStatus (reading.effects env.arguments), Sequence.intendedEffectBytes (reading.effects env.arguments)⟩) :=
  ⟨single_source_checks, actual_correspondence _, SourceEndpoints.single PhysicalSource.actualSources workers execution contracts toolContract accepted⟩

/-- The certified package declarations, completion arms and statement/call readers
accompany the worker interpretation and execution on the original bundle. -/
theorem packed (outer : Application.OuterReaders) (units : ApplicationUnits.Native.Calls)
    (unitSource : ApplicationUnits.InterpretedSource units) (cells : ArrayBindings.InitializerCells.Storage)
    (ambient : ApplicationNative.Locals) (storage : ApplicationPackageSourceBridge.WrapperStorage)
    (backing : WorkerScanner.PackageCompletion.ObjectStorage)
    {sources : ApplicationUnits.Bundle} (represented : sources.Representable)
    {Artifact : Type} {tools : Silver.ApplicationPackageOriginal.OriginalTools.Tools Artifact}
    (toolContract : Application.CurrentTools.ToolContract
      ((libraries workers execution contracts outer units unitSource cells).context ambient) tools) :
    let lib := libraries workers execution contracts outer units unitSource cells
    let ctx := lib.context ambient
    let actual := WorkerScanner.PackedApplication.callees lib sources represented storage backing
    (ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)).accepted = true →
      ApplicationPackageSourceBridge.Actual.CheckedSource ∧
      Correspondence (readers workers execution contracts).physical ∧
      ∃ reading : Application.CurrentTools.Reading ctx sources, ∃ artifact steps,
        Application.CurrentTools.CheckedExecution tools reading artifact steps (readers workers execution contracts) := by
  dsimp only
  intro accepted
  exact ⟨ApplicationPackageSourceBridge.Actual.checked_source, actual_correspondence _,
    SourceEndpoints.packed PhysicalSource.actualSources workers execution contracts outer units unitSource
      cells ambient storage backing represented toolContract accepted⟩

end Silver.ScalarFunctions.Initializers.CurrentSource

end
