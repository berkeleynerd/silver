module

public import Silver.ScalarCallPhysicalSource
public import Silver.ScalarInitializerPackedPhysicalSource
public import Silver.ScalarInitializerPackedExecutionBounds
public import Silver.ScalarInitializerSingleToolAssurance

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.SourceEndpoints
open Compose Occurrence.Mixed ConditionNative ConditionNative.Reached MainPhysical

/-- One interpretation of the checked compiler routines is fixed before
selecting a program. Its source equations and GNATproved native contracts are
the documented interpretation premises, not facts supplied by a Silver author. -/
def readers (source : PhysicalSource.Sources Silver.Source.outputBodyTokens) (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers) : Application.PackedReaders :=
  Application.PackedReaders.ofSource source execution contracts

theorem physical (source : PhysicalSource.Sources Silver.Source.outputBodyTokens) (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers) :
    (readers source workers execution contracts).physical.toPhysicalWorkers = workers := rfl

variable (source : PhysicalSource.Sources Silver.Source.outputBodyTokens) (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)

/-- The physical public selector's native contracts produce the original
compilation witness. Worker evidence is derived for that same witness. -/
include source execution contracts in
theorem selected {text result}
    (wrappers : Single.PublicContracts ((Single.physicalForms withinWorkBudget).bind withinWorkBudget) text result)
    (accepted : result.accepts = true) :
    ∃ reading : Single.SelectedCompilation withinWorkBudget text result,
      reading.SourceAssurance ∧ reading.WorkerReads workers := by
  obtain ⟨reading, assured⟩ := Single.actual_selected_compile.2.2.2 text result wrappers accepted
  exact ⟨reading, assured, reading.workerReads (readers source workers execution contracts).physical⟩

/-- The same source reading supplies the generated checks, physical worker
sites and observable behavior, including failed external output operations. -/
include source execution contracts in
theorem single {Artifact : Type} {tools : OriginalSourceTools.Operations Source Artifact}
    (toolContract : Single.SourceTools.Contract tools) {text : Source}
    (accepted : Single.SourceTools.accepts text = true) :
    ∃ (reading : Single.SourceTools.Reading text) (artifact : Artifact) (steps : Nat),
      reading.SourceAssurance ∧ reading.WorkerReads workers ∧
      Single.SourceTools.Pipeline tools text artifact steps ∧
      ∀ env, tools.execute artifact env (reading.observe env) ∧
        (∀ result, tools.execute artifact env result → result = reading.observe env ∧
          Sequence.TraceOutcome env.output 0 (reading.effects env.arguments) result) ∧
        (env.Healthy → tools.execute artifact env
          ⟨Sequence.expectedEffectStatus (reading.effects env.arguments), Sequence.intendedEffectBytes (reading.effects env.arguments)⟩) := by
  obtain ⟨_, _, _, _, _, complete⟩ := Single.SourceTools.actual_single_file_tools toolContract
  obtain ⟨reading, artifact, steps, assured, pipeline, observed⟩ := complete text accepted
  exact ⟨reading, artifact, steps, assured,
    reading.workerReads (readers source workers execution contracts).physical, pipeline, observed⟩

/-- Retain the original outer and unit interpreters and concrete initializer
storage while selecting the same fixed scalar readers as the single-file path. -/
def libraries (outer : Application.OuterReaders) (units : ApplicationUnits.Native.Calls)
    (unitSource : ApplicationUnits.InterpretedSource units) (cells : ArrayBindings.InitializerCells.Storage) :
    Application.SourceLibraries :=
  ⟨readers source workers execution contracts, outer, units, unitSource, cells⟩

theorem packed (outer : Application.OuterReaders) (units : ApplicationUnits.Native.Calls)
    (unitSource : ApplicationUnits.InterpretedSource units) (cells : ArrayBindings.InitializerCells.Storage)
    (ambient : ApplicationNative.Locals) (storage : ApplicationPackageSourceBridge.WrapperStorage)
    {sources : ApplicationUnits.Bundle} (represented : sources.Representable)
    {Artifact : Type} {tools : Silver.ApplicationPackageOriginal.OriginalTools.Tools Artifact}
    (toolContract : Application.CurrentTools.ToolContract
      ((libraries source workers execution contracts outer units unitSource cells).context ambient) tools) :
    let lib := libraries source workers execution contracts outer units unitSource cells
    let ctx := lib.context ambient
    let actual := Application.PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage
    (ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)).accepted = true →
      ∃ reading : Application.CurrentTools.Reading ctx sources, ∃ artifact steps,
        Application.CurrentTools.CheckedExecution tools reading artifact steps (readers source workers execution contracts) :=
  (libraries source workers execution contracts outer units unitSource cells).execution ambient storage represented toolContract

end Silver.ScalarFunctions.Initializers.SourceEndpoints

end
