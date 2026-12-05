module

public import Silver.ScalarInitializerSingleObservations
public import Silver.ScalarInitializerSelectedHeaderBounds
public import Silver.ScalarExecutableMainBounds
public import Silver.ScalarExecutableMainCallees
public import Silver.ScalarInitializerSingleWorkerReads
public import Silver.ScalarInitializerSingleCompileSourceChecks
public import Silver.ApplicationStringBoundsPaths

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Packages

/-- The public selector results obtained from this one physical form
reader. The verified executable postconditions also identify this record. -/
noncomputable def physicalResults (text : Source) : PublicResults :=
  let native := (physicalForms withinWorkBudget).bind withinWorkBudget
  ⟨Outer.memberBody.eval native text, Outer.argumentsBody.eval native text, Outer.assignmentBody.eval native text,
   Outer.outputBody.eval native text, metadataSelector.eval .functions native.formResult text,
   metadataSelector.eval .procedures native.formResult text,
   ProcedureDirectUsesNative.select native.formResult text⟩

theorem physicalContracts (text : Source) :
    PublicContracts ((physicalForms withinWorkBudget).bind withinWorkBudget) text (physicalResults text) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PublicContracts.physical {text result} (publicCalls :
    PublicContracts ((physicalForms withinWorkBudget).bind withinWorkBudget) text result) :
    result = physicalResults text := by
  cases result
  rcases publicCalls with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- The selected reading fixes Main's declaration and body checks once.
Its header bound trace retains the actual stores and includes nested call
arguments. Each executed statement retains actual and modeled operand bounds. -/
structure SelectedCompilation.SourceAssurance {budget text result}
    (reading : SelectedCompilation budget text result) : Prop where
  only : ∀ other : SelectedCompilation budget text result, other = reading
  fragment : ∀ check ∈ reading.main.checks, check.InFragment
  discharge : Semantics.discharge (reading.main.checks.map Predicate.Check.toObligation) = true ∧
    ∃ steps, steps ≤ reading.main.checks.length + 1 ∧
      Semantics.DischargeSteps (reading.main.checks.map Predicate.Check.toObligation) true steps
  headerBounds : HeaderBoundsAt (.single text) [] .empty {} (MainWalk.singleStart (singleHeader text reading.form.hasArguments) 1)
    reading.main.option reading.main.final reading.main.rows
  workers : ∀ physical : Mixed.ConditionNative.Reached.PhysicalLibrary, reading.WorkerReads physical.toPhysicalWorkers
  localCallees : reading.main.declarations.ClosedCallees
  bodyBounds : reading.main.BodyBounds
  stringPaths : Applications.StringPathBounds reading.main.checks reading.main.final.parser.names reading.main.body
  execution : ∀ raw : Arguments.Runtime.Arguments, ∃ stores,
    Executed (.single text) (start text reading.form) {} (sourceMainInputs [] reading.main.option raw) (freshStores emptyFrame)
      reading.main.rows (some reading.main.initial) ⟨reading.main.final.functions, reading.main.final.procedures, .empty⟩
      (mainScan (.single text) .ordinary (start text reading.form) {}) reading.main.code stores (reading.runtime raw) ∧
    let env : Occurrence.Mixed.Statements.Environment := ⟨reading.main.final.functions, reading.main.final.procedures, .empty⟩
    Occurrence.Mixed.Executable.run (env.functions.bodies (initialState [])) stores.texts (contextOf (start text reading.form))
      env localLayout (mainRuntime (sourceMainInputs [] reading.main.option raw) stores) reading.main.code = some (reading.runtime raw)
  outcomes : ∀ environment : Sequence.Environment,
    let effects := (reading.runtime environment.arguments).effects
    Sequence.TraceOutcome environment.output 0 effects (reading.observe environment) ∧
      (environment.Healthy → reading.observe environment = ⟨Sequence.expectedEffectStatus effects, Sequence.intendedEffectBytes effects⟩)
  invalidArguments : result.arguments = true → ∀ environment : Sequence.Environment,
    Arguments.Runtime.inputIsValid environment.arguments = false →
    let events := (reading.runtime environment.arguments).effects
    Sequence.Effect.reject ∈ events ∧ NoOutput events ∧ reading.observe environment = ⟨1, []⟩

theorem SelectedCompilation.sourceAssurance {budget text result} (reading : SelectedCompilation budget text result) :
    reading.SourceAssurance := by
  have inventory (check : Predicate.Obligation) (member : check ∈ reading.main.body) :
      Predicate.Check.path check ∈ reading.main.checks :=
    List.mem_append_right _ (List.mem_map.mpr ⟨check, member, rfl⟩)
  have beginning := reading.main.declarations.replay [] (reading.main.initialFit [])
  refine ⟨fun other => other.unique reading, reading.main.fragment, reading.discharge, reading.main.headerBounds,
    reading.workerReads, reading.main.declarations.closedCallees, reading.main.bodyBounds,
    Applications.StringPathBounds.of_checks beginning.objects.prefixAtBegin.texts.count inventory
      (fun check member => reading.main.fragment _ (inventory check member)), ?_, ?_, reading.invalid_arguments⟩
  · intro raw
    obtain ⟨stores, answer, reached, executed⟩ := reading.main.execution raw
    cases Option.some.inj (reached.symm.trans (reading.ran raw))
    obtain ⟨checkedStores, initialized, bounds⟩ := reading.main.bodyBounds.atResult raw (reading.ran raw)
    cases Option.some.inj (initialized.symm.trans executed.elaborated)
    exact ⟨stores, executed, bounds⟩
  · intro environment
    exact ⟨reading.specified environment, reading.healthy environment⟩

/-- The checked Output_Profile body and specification use the same original
source and work budget for every Compile selector and subsequent invocation. -/
theorem actual_selected_compile :
    Checked Silver.Source.outputBodyTokens ∧ SpecChecked Silver.Source.outputSpecTokens ∧
    MetadataChecked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens ∧
    ∀ text result, PublicContracts ((physicalForms withinWorkBudget).bind withinWorkBudget) text result →
      result.accepts = true → ∃ reading : SelectedCompilation withinWorkBudget text result, reading.SourceAssurance := by
  refine ⟨actual_checked, actual_spec_checked, actual_metadata_checked, ?_⟩
  intro text result wrappers accepted
  obtain ⟨reading⟩ := selectedCompileExecution (physicalForms_equations withinWorkBudget) wrappers accepted
  exact ⟨reading, reading.sourceAssurance⟩

theorem admitted_execution {text} (accepted : (physicalResults text).accepts = true) :
    ∃ reading : SelectedCompilation withinWorkBudget text (physicalResults text), reading.SourceAssurance :=
  actual_selected_compile.2.2.2 text _ (physicalContracts text) accepted

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
