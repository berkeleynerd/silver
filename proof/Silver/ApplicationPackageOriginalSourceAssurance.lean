module

public import Silver.ApplicationPackageOriginalToolAssurance
public import Silver.ApplicationPackageSourceActual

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
    imports.main, imports.mainOther, imports.mainReaders, imports.native.boundary imports.other⟩

/-- Acceptance of the actual interpreted Analyze procedure constructs the
source-only executable witness and all assurance facts separately. The original
Bundle is preserved, and runtime safety covers every actual argument list. -/
theorem Imports.accepted_assurance (imports : Imports) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (accepted : (ApplicationAdmission.Native.analyzeBody.eval
      (ApplicationAdmission.Native.modelCallees
        (imports.native.calls imports.booleans.condition imports.mainOther imports.other)) locals).accepted = true) :
    ApplicationPackageSourceBridge.Actual.CheckedSource ∧
      ∃ program : OriginalTools.Program imports.context (locals .bundle "sources"),
        program.source.NativeFacts ∧ program.source.Checked ∧ program.source.Semantic ∧
          program.source.InitialValues ∧ program.source.HeaderBounds ∧ program.source.RuntimeSound ∧
          program.SourceInitialized ∧ program.source.BodyBounds program.source.checks := by
  obtain ⟨source, native, checked, semantic, values, bounds, runtime⟩ :=
    interpreted_bound_assurance imports.native imports.booleans
      ApplicationPackageSourceBridge.Actual.checked_source.boolean imports.recursive imports.packageOther
      imports.packageInterpreted imports.mainOther imports.mainReaders imports.mainInterpreted
      imports.other locals represented accepted
  obtain ⟨fallback, argument⟩ := source.original_argument native
  let program : OriginalTools.Program imports.context (locals .bundle "sources") := ⟨source, fallback, argument⟩
  exact ⟨ApplicationPackageSourceBridge.Actual.checked_source,
    program, native, checked, semantic, values, bounds, runtime,
    program.source_initialized values, program.body_bounds native checked semantic⟩

/-- Actual native acceptance derives the complete finite schema fragment,
then faithful generation and fragment-only external completion yield a proof
and build of the original Bundle. The same artifact realizes the specified
output/failure trace for every environment and runtime argument list. -/
theorem Imports.executable_pipeline (imports : Imports) {Artifact : Type}
    (tools : Tools imports.context Artifact) (contract : ToolContract tools)
    (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (accepted : (ApplicationAdmission.Native.analyzeBody.eval
      (ApplicationAdmission.Native.modelCallees
        (imports.native.calls imports.booleans.condition imports.mainOther imports.other)) locals).accepted = true) :
    ApplicationPackageSourceBridge.Actual.CheckedSource ∧
      ∃ (program : OriginalTools.Program imports.context (locals .bundle "sources")) (artifact : Artifact) (steps : Nat),
        program.source.NativeFacts ∧ program.source.Checked ∧ program.source.Semantic ∧
        program.source.InitialValues ∧ program.source.HeaderBounds ∧ program.source.RuntimeSound ∧
        program.SourceInitialized ∧ program.source.BodyBounds program.source.checks ∧
        program.source.checks.map Predicate.Check.toObligation = program.source.obligations ∧
        BoundedFragment program.source.checks ∧ Semantics.discharge program.source.obligations = true ∧
        (∃ dischargeSteps, dischargeSteps ≤ program.source.obligations.length + 1 ∧
          Semantics.DischargeSteps program.source.obligations true dischargeSteps) ∧
        Pipeline tools (locals .bundle "sources") program artifact steps ∧
        ∀ environment,
          tools.execute artifact environment (program.execute environment) ∧
          (∀ result, tools.execute artifact environment result → program.SpecifiedOutcome environment result) ∧
          (environment.Healthy → tools.execute artifact environment
            ⟨program.expectedStatus environment, program.intendedBytes environment⟩) := by
  obtain ⟨actual, program, native, checked, semantic, values, bounds, runtime, initialized, bodyBounds⟩ :=
    imports.accepted_assurance locals represented accepted
  obtain ⟨artifact, steps, pipeline⟩ := automatic_pipeline contract program native checked semantic
  have terminates := Semantics.discharge_terminates program.source.obligations
  rw [semantic.discharged] at terminates
  exact ⟨actual, program, artifact, steps, native, checked, semantic, values, bounds, runtime, initialized, bodyBounds,
    program.source.checks_exact, program.source.checks_fragment native checked semantic,
    semantic.discharged, terminates, pipeline,
    pipeline_execution contract program native checked semantic pipeline⟩

end Silver.ApplicationPackageOriginal.Actual
