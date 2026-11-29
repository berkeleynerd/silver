module

public import Silver.ApplicationPackageOriginalToolAssurance
public import Silver.ApplicationPackageSourceActual
public import Silver.ApplicationPackageNativeWrapper

@[expose] public section

/-! Authoritative compiler-source interpretation, original Bundle semantics,
complete automatic obligation discharge and the same-Bundle external-tool
pipeline. The imported native libraries supply full-domain source equations;
the literal compiler-source checks are constructed internally. No accepted
program, semantic checker, obligation or runtime-safety certificate is assumed. -/
namespace Silver.ApplicationPackageOriginal.Actual
open Compose Compose.Expressions ApplicationPackageBodies.Recursive
open OriginalTools ApplicationPackageSourceEffects

/-- The already specified native imported-call boundary. These are library
interpretations and reader identities, not facts about any accepted Bundle.
Every authoritative extraction check is supplied by SourceActual below. -/
structure Imports where
  completion : ApplicationPackageCompletion.Library
  main : ApplicationPackageMain.BodyLibraries
  chargeCalls : Compose.Expressions.Calls
  chargeDomain : StateDomain
  chargeImports : RawHelperEquations chargeCalls (domain := chargeDomain)
  units : ApplicationUnits.Native.Calls
  unitSource : ApplicationUnits.InterpretedSource units
  outputCalls : Output.Calls
  output : Output.PrimitiveCalls
  outputSource : Output.Expressions.PrimitiveInterpretation outputCalls output
  booleans : BooleanElaboration.Native.SourceImports.Library completion.objects
  recursive : ApplicationPackageBodies.RecursiveSource.Libraries
  packageOther : Readers
  packageInterpreted : completion.readers = ApplicationPackageBodies.SourceSyntax.sourceReaders
    (recursive.readers (ReaderEffectsImports.boundReaders completion.leaves.effects packageOther))
  mainOther : ApplicationPackageMain.Calls
  mainReaders : Readers
  mainInterpreted : main.readers = ApplicationPackageBodies.SourceSyntax.sourceReaders mainReaders
  other : ApplicationAdmission.Calls

def Imports.native (imports : Imports) :
    ApplicationPackageSourceBridge.InterpretedSource Source.outputSpecTokens Source.outputBodyTokens
      Source.scalarExpressionSpecTokens Source.packageBindingsSpecTokens :=
  ApplicationPackageSourceBridge.Actual.interpreted imports.completion imports.main
    imports.chargeCalls imports.chargeDomain imports.chargeImports imports.units imports.unitSource
    imports.outputCalls imports.output imports.outputSource

noncomputable def Imports.context (imports : Imports) : OriginalTools.Context :=
  ⟨imports.completion, imports.booleans.condition,
    imports.recursive.readers (ReaderEffectsImports.boundReaders imports.completion.leaves.effects imports.packageOther),
    imports.main, imports.mainOther, imports.mainReaders, imports.native.boundary imports.other,
    imports.packageInterpreted, imports.mainInterpreted⟩

theorem Imports.admitted_of_native (imports : Imports) (storage : ApplicationPackageSourceBridge.WrapperStorage)
    (locals : ApplicationNative.Locals) (represented : (locals .bundle "sources").Representable)
    (accepted : (ApplicationAdmission.Native.analyzeBody.eval
      (imports.native.nativeCallees imports.booleans.condition imports.mainOther storage) locals).accepted = true) :
    imports.context.Admitted (locals .bundle "sources") := by
  rw [imports.native.native_modelCallees imports.booleans.condition imports.mainOther imports.other storage
    locals represented, imports.native.analysis imports.booleans.condition imports.mainOther imports.other
    locals represented] at accepted
  have same := ApplicationAdmission.package_main_imports imports.completion imports.booleans.condition
    imports.main imports.mainOther (imports.native.boundary imports.other) (locals .bundle "sources") represented
  change ApplicationAdmission.analyzeApplication (imports.native.calls imports.booleans.condition
      imports.mainOther imports.other) (locals .bundle "sources") =
    ApplicationAdmission.analyzeApplication (imports.native.model imports.booleans.condition
      imports.mainOther imports.other) (locals .bundle "sources") at same
  exact ⟨represented, (congrArg ApplicationAdmission.AnalysisResult.accepted same).trans accepted⟩

/-- Native acceptance supplies an original program with its own argument's
header traces and runtime soundness. Every independent source reading agrees
on its complete ordered checks and process result. -/
theorem Imports.accepted_assurance (imports : Imports) (storage : ApplicationPackageSourceBridge.WrapperStorage)
    (locals : ApplicationNative.Locals) (represented : (locals .bundle "sources").Representable)
    (accepted : (ApplicationAdmission.Native.analyzeBody.eval
      (imports.native.nativeCallees imports.booleans.condition imports.mainOther storage) locals).accepted = true) :
    ApplicationPackageSourceBridge.Actual.CheckedSource ∧
      ∃ program : OriginalTools.Program imports.context (locals .bundle "sources"),
        program.Selected ∧ program.source.NativeFacts ∧ program.source.Checked ∧ program.source.Semantic ∧
          program.source.InitialValues ∧ program.source.HeaderBoundsAt program.fallback ∧
          program.source.RuntimeSoundAt program.fallback ∧ program.SourceInitialized ∧
          program.source.BodyBounds program.source.checks ∧
          ∀ original : OriginalTools.Program imports.context (locals .bundle "sources"),
            program.source.checks = original.source.checks ∧
              ∀ environment, program.execute environment = original.execute environment := by
  have admitted := imports.admitted_of_native storage locals represented accepted
  let reading := imports.context.read (locals .bundle "sources") admitted
  let program := reading.program
  have native : program.source.NativeFacts := reading.native
  have checked : program.source.Checked := reading.checked
  have semantic := program.source.semantic native checked
    (ReaderEffectsImports.bound imports.recursive imports.completion.leaves.effects imports.packageOther)
  have values := program.source.initial_values imports.booleans
    ApplicationPackageSourceBridge.Actual.checked_source.boolean native
  exact ⟨ApplicationPackageSourceBridge.Actual.checked_source, program, ⟨admitted, rfl⟩, native, checked,
    semantic, values, program.source.header_bounds_at native checked program.argument,
    program.source.runtime_sound_at native checked semantic program.argument,
    program.source_initialized values, program.body_bounds native checked semantic, program.observations⟩

/-- Parsing, generation and build consume the original Bundle. For each
independent reading, emitted checks refine its original schemas and the
built artifact realizes exactly its process result, including failures. -/
theorem Imports.executable_pipeline (imports : Imports) {Artifact : Type}
    (tools : Tools Artifact) (contract : ToolContract imports.context tools)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (accepted : (ApplicationAdmission.Native.analyzeBody.eval
      (imports.native.nativeCallees imports.booleans.condition imports.mainOther storage) locals).accepted = true) :
    ApplicationPackageSourceBridge.Actual.CheckedSource ∧
      ∃ (program : OriginalTools.Program imports.context (locals .bundle "sources")) (artifact : Artifact) (steps : Nat),
        program.Selected ∧ program.source.NativeFacts ∧ program.source.Checked ∧ program.source.Semantic ∧
        program.source.InitialValues ∧ program.source.HeaderBoundsAt program.fallback ∧
        program.source.RuntimeSoundAt program.fallback ∧ program.SourceInitialized ∧
        program.source.BodyBounds program.source.checks ∧
        program.source.checks.map Predicate.Check.toObligation = program.source.obligations ∧
        BoundedFragment program.source.checks ∧ Semantics.discharge program.source.obligations = true ∧
        (∃ dischargeSteps, dischargeSteps ≤ program.source.obligations.length + 1 ∧
          Semantics.DischargeSteps program.source.obligations true dischargeSteps) ∧
        Pipeline tools (locals .bundle "sources") artifact steps ∧
        ∀ original : OriginalTools.Program imports.context (locals .bundle "sources"),
          program.source.checks = original.source.checks ∧
          (∀ checks generationSteps, tools.generate (locals .bundle "sources") checks generationSteps →
            ∀ check ∈ checks, ∃ schema ∈ original.source.checks, check.Refines schema) ∧
          ∀ environment,
            program.execute environment = original.execute environment ∧
            tools.execute artifact environment (original.execute environment) ∧
            (∀ result, tools.execute artifact environment result →
              result = original.execute environment ∧ original.SpecifiedOutcome environment result) ∧
            (environment.Healthy → tools.execute artifact environment
              ⟨original.expectedStatus environment, original.intendedBytes environment⟩) := by
  obtain ⟨actual, program, selected, native, checked, semantic, values, bounds, runtime, initialized,
    bodyBounds, agrees⟩ :=
    imports.accepted_assurance storage locals represented accepted
  obtain ⟨artifact, steps, pipeline⟩ := automatic_pipeline contract program native checked semantic
  have terminates := Semantics.discharge_terminates program.source.obligations
  rw [semantic.discharged] at terminates
  refine ⟨actual, program, artifact, steps, selected, native, checked, semantic, values, bounds, runtime,
    initialized, bodyBounds, program.source.checks_exact, program.source.checks_fragment native checked semantic,
    semantic.discharged, terminates, pipeline, ?_⟩
  intro original
  obtain ⟨schemas, behavior⟩ := agrees original
  refine ⟨schemas, fun _ _ generated => contract.generation_for original (program.admitted native) generated, ?_⟩
  have facts : original.source.NativeFacts ∧ original.source.Checked ∧ original.source.Semantic := by
    rw [← program.unique original]
    exact ⟨native, checked, semantic⟩
  intro environment
  exact ⟨behavior environment, pipeline_execution contract original facts.1 facts.2.1 facts.2.2 pipeline environment⟩

end Silver.ApplicationPackageOriginal.Actual
