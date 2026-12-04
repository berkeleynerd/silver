module

public import Silver.ScalarWorkerSinglePublic
public import Silver.ScalarInitializerSingleToolAssurance

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence.Mixed ConditionNative.Reached

/-- The public calls all interpret the source form with the fixed
declaration and body workers, at the same original source and work budget. -/
noncomputable def singleResults (w : PhysicalWorkers) (text : Source) : Single.PublicResults :=
  let native := (singleFormCalls w).outer withinWorkBudget
  ⟨Outer.memberBody.eval native text, Outer.argumentsBody.eval native text, Outer.assignmentBody.eval native text,
    Outer.outputBody.eval native text, Single.metadataSelector.eval .functions native.formResult text,
    Single.metadataSelector.eval .procedures native.formResult text,
    ProcedureDirectUsesNative.select native.formResult text⟩

theorem single_results (lib : PhysicalLibrary) (text : Source) :
    singleResults lib.toPhysicalWorkers text = Single.physicalResults text :=
  ((single_public_contracts lib withinWorkBudget text _).mp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).physical

/-- The single-source driver first tests the null profile and otherwise
uses the result of the output selector backed by these workers. -/
noncomputable def singleAccepts (w : PhysicalWorkers) (text : Source) : Bool :=
  if Silver.accepts text then true else (singleResults w text).accepts

theorem single_accepts (lib : PhysicalLibrary) (text : Source) :
    singleAccepts lib.toPhysicalWorkers text = Single.SourceTools.accepts text := by
  unfold singleAccepts Single.SourceTools.accepts
  rw [single_results lib text]

/-- Each observed selector result identifies the original compilation whose
headers, statements and local callees use the same source worker family. -/
theorem selected (lib : PhysicalLibrary) {text result}
    (wrappers : Single.PublicContracts ((singleFormCalls lib.toPhysicalWorkers).outer withinWorkBudget) text result)
    (accepted : result.accepts = true) :
    ∃ reading : Single.SelectedCompilation withinWorkBudget text result,
      reading.SourceAssurance ∧ reading.WorkerReads lib.toPhysicalWorkers := by
  have observed := (single_public_contracts lib withinWorkBudget text result).mp wrappers
  obtain ⟨reading, assured⟩ := Single.actual_selected_compile.2.2.2 text result observed accepted
  exact ⟨reading, assured, reading.workerReads lib⟩

/-- A driver acceptance on the worker-backed selector yields all tool steps
and execution observations for the same source, including failed output. -/
theorem single (lib : PhysicalLibrary) {Artifact : Type} {tools : OriginalSourceTools.Operations Source Artifact}
    (toolContract : Single.SourceTools.Contract tools) {text : Source}
    (accepted : singleAccepts lib.toPhysicalWorkers text = true) :
    ∃ (reading : Single.SourceTools.Reading text) (artifact : Artifact) (steps : Nat),
      reading.SourceAssurance ∧ reading.WorkerReads lib.toPhysicalWorkers ∧
      Single.SourceTools.Pipeline tools text artifact steps ∧
      ∀ env, tools.execute artifact env (reading.observe env) ∧
        (∀ result, tools.execute artifact env result → result = reading.observe env ∧
          Sequence.TraceOutcome env.output 0 (reading.effects env.arguments) result) ∧
        (env.Healthy → tools.execute artifact env
          ⟨Sequence.expectedEffectStatus (reading.effects env.arguments), Sequence.intendedEffectBytes (reading.effects env.arguments)⟩) := by
  rw [single_accepts lib text] at accepted
  obtain ⟨_, _, _, _, _, complete⟩ := Single.SourceTools.actual_single_file_tools toolContract
  obtain ⟨reading, artifact, steps, assured, pipeline, observed⟩ := complete text accepted
  exact ⟨reading, artifact, steps, assured, reading.workerReads lib, pipeline, observed⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
