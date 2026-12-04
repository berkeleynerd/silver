module

public import Silver.ScalarInitializerPackageInventoryAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ApplicationAdmission ApplicationPackageInitializers

variable {imports : Imports} {reader : BooleanElaboration.Native.Reader} {sources : ApplicationUnits.Bundle}
  {represented : sources.Representable} {ambient : ApplicationNative.Locals} {answer : AnalysisResult}

/-- The original public and private declarations, installed routines, and
selected Main supply one reading for all arguments and output environments. -/
structure Program.Reading (program : Program imports reader sources represented ambient answer) where
  initialized : Initialization program
  main : PackedReading imports.main sources program.specification.exports program.packageResult.info program.routines program.library
  installed : PackageNative.PrefixFacts program.packageResult.info main.final.functions program.library

theorem Program.reading (program : Program imports reader sources represented ambient answer) (initialized : Initialization program) :
    Nonempty program.Reading := by
  obtain ⟨main, installed⟩ := program.selected.reading
  exact ⟨⟨initialized, main, installed⟩⟩

theorem accepted_reading (booleans : BooleanElaboration.Native.SourceImports.Current.Library)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens) (imports : Imports)
    (ambient : ApplicationNative.Locals) (represented : (ambient .bundle "sources").Representable) :
    let sources := ambient .bundle "sources"
    let calls := imports.wrapper booleans.condition sources represented ambient
    let answer := ApplicationAdmission.Native.analyzeBody.eval (ApplicationAdmission.Native.modelCallees calls) ambient
    answer.accepted = true → ∃ program : Program imports booleans.condition sources represented ambient answer,
      Nonempty program.Reading := by
  dsimp only
  intro accepted
  obtain ⟨program, ⟨initialized⟩⟩ := accepted_execution booleans checked imports ambient represented accepted
  exact ⟨program, program.reading initialized⟩

namespace Program.Reading
variable {program : Program imports reader sources represented ambient answer}

/-- Public initializers precede private state initializers. Each completion
contributes its own checks in declaration order, followed by Main's checks. -/
noncomputable def checks (reading : program.Reading) : List Predicate.Check :=
  ((specificationObligations (sources.prefix .packageSpecification) reading.initialized.specRows).map Predicate.Check.path ++
    (reading.initialized.stateRows.flatMap (stateObjectObligations (sources.prefix .packageBody))).map Predicate.Check.path) ++
    (program.routineChecks ++ reading.main.checks)

private theorem path_fragment {rows : List Predicate.Obligation} (safe : discharged rows = true)
    {check : Predicate.Check} (member : check ∈ rows.map Predicate.Check.path) : check.InFragment := by
  obtain ⟨obligation, found, rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp safe obligation found

theorem fragment (reading : program.Reading) : ∀ check ∈ reading.checks, check.InFragment := by
  intro check member
  rcases List.mem_append.mp member with declarations | executable
  · exact (List.mem_append.mp declarations).elim (path_fragment reading.initialized.specChecks)
      (path_fragment reading.initialized.stateChecks)
  · exact (List.mem_append.mp executable).elim (program.routineSource.chain.fragment check) (reading.main.fragment check)

theorem discharge (reading : program.Reading) :
    Semantics.discharge (reading.checks.map Predicate.Check.toObligation) = true ∧
      ∃ steps, steps ≤ reading.checks.length + 1 ∧
        Semantics.DischargeSteps (reading.checks.map Predicate.Check.toObligation) true steps := by
  have finished : Semantics.discharge (reading.checks.map Predicate.Check.toObligation) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    obtain ⟨check, found, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (reading.fragment check found)
  obtain ⟨steps, bound, ran⟩ := Semantics.discharge_terminates (reading.checks.map Predicate.Check.toObligation)
  rw [finished] at ran
  exact ⟨finished, steps, by simpa only [List.length_map] using bound, ran⟩

theorem run_isSome (reading : program.Reading) (raw : Arguments.Runtime.Arguments) : (reading.main.run raw).isSome := by
  obtain ⟨_, _, reached, _⟩ := reading.main.execution raw
  simp only [reached, Option.isSome_some]

/-- Evaluate the recorded declarations and block at these arguments. Their
execution proof recovers a result for every argument list. -/
noncomputable def runtime (reading : program.Reading) (raw : Arguments.Runtime.Arguments) : Statements.Runtime :=
  (reading.main.run raw).get (reading.run_isSome raw)

theorem ran (reading : program.Reading) (raw : Arguments.Runtime.Arguments) :
    reading.main.run raw = some (reading.runtime raw) := (Option.some_get _).symm

section
attribute [local irreducible] fromHeader packageDeclarations

/-- The public argument flag comes from the same final declaration frame
whose source-selected path supplies the runtime argument initializer. -/
theorem argumentFlag (reading : program.Reading) :
    answer.usesArguments = reading.main.option.isSome := by
  have replay := reading.main.declarations.replay [] (reading.main.initialFit [])
  have physical : Cursor.state reading.main.final =
      packageDeclarations (bodyHelpers imports.main) sources program.specification.exports program.packageResult.info := by
    simpa only [packedHeaderCursor, packageDeclarations, Cursor.state] using replay.physical
  have flag : decide (reading.main.final.parser.dynamicFirst ≠ 0) = reading.main.option.isSome :=
    replay.objects.prefixAtBegin.reader.arguments
  let read := packageDeclarations (bodyHelpers imports.main) sources program.specification.exports program.packageResult.info
  calc
    answer.usesArguments = decide (read.control.dynamicFirst ≠ 0) := by
      exact congrArg AnalysisResult.usesArguments program.selected.2.2.1.returned
    _ = decide (reading.main.final.parser.dynamicFirst ≠ 0) :=
      (congrArg (fun s : State => decide (s.control.dynamicFirst ≠ 0)) physical).symm
    _ = reading.main.option.isSome := flag
end

/-- Invalid process input reaches a returning Reject without output, even
when the external output environment is unhealthy. -/
theorem invalid_trace (reading : program.Reading) (arguments : answer.usesArguments = true)
    {raw : Arguments.Runtime.Arguments} (invalid : Arguments.Runtime.inputIsValid raw = false) :
    Sequence.Effect.reject ∈ (reading.runtime raw).effects ∧ Predicate.NoOutput (reading.runtime raw).effects := by
  have option : reading.main.option.isSome = true := reading.argumentFlag.symm.trans arguments
  have selected := reading.main.declarations.path.argumentFlag.symm.trans option
  exact reading.main.invalid_trace selected invalid (reading.ran raw)

theorem effects_valid (reading : program.Reading) (raw : Arguments.Runtime.Arguments) :
    Sequence.EffectsValid (reading.runtime raw).effects := by
  obtain ⟨_, result, reached, executed⟩ := reading.main.execution raw
  rw [Option.some.inj ((reading.ran raw).symm.trans reached)]
  exact executed.fitted.effects

noncomputable def observe (reading : program.Reading) (environment : Sequence.Environment) : Output.Runtime.ProcessResult :=
  Sequence.executeEffects environment.output 0 (reading.runtime environment.arguments).effects

theorem invalid_observation (reading : program.Reading) (arguments : answer.usesArguments = true)
    (environment : Sequence.Environment) (invalid : Arguments.Runtime.inputIsValid environment.arguments = false) :
    Sequence.Effect.reject ∈ (reading.runtime environment.arguments).effects ∧
      Predicate.NoOutput (reading.runtime environment.arguments).effects ∧
      reading.observe environment = ⟨1, []⟩ := by
  have trace := reading.invalid_trace arguments invalid
  exact ⟨trace.1, trace.2, Predicate.noOutput_rejected_effects _ trace.2 trace.1 environment.output 0⟩

theorem specified (reading : program.Reading) (environment : Sequence.Environment) :
    Sequence.TraceOutcome environment.output 0 (reading.runtime environment.arguments).effects (reading.observe environment) :=
  Sequence.effects_execution_specified _ _ _

theorem healthy (reading : program.Reading) {environment : Sequence.Environment} (ok : environment.Healthy) :
    let effects := (reading.runtime environment.arguments).effects
    reading.observe environment = ⟨Sequence.expectedEffectStatus effects, Sequence.intendedEffectBytes effects⟩ :=
  Sequence.healthy_effects _ ok _ (reading.effects_valid _)

/-- Original package and Main readings fix the ordered schemas and every
event before the external output replies are interpreted. -/
theorem observations_of_readers {other : Program imports reader sources represented ambient answer}
    (bodies : PackageNative.BodyAgreement (.packed sources .packageBody))
    (mains : ∀ first second : PackedReading imports.main sources program.specification.exports program.packageResult.info
      program.routines program.library, first = second)
    (one : program.Reading) (two : other.Reading) :
    one.checks = two.checks ∧
      (∀ raw, (one.runtime raw).effects = (two.runtime raw).effects) ∧
      ∀ environment, one.observe environment = two.observe environment := by
  cases program.unique_of_bodies bodies other
  rcases one with ⟨initialized, main, _⟩
  rcases two with ⟨initialized', main', _⟩
  cases initialized.unique initialized'
  cases mains main main'
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

end Program.Reading
end Silver.ScalarFunctions.Initializers.MainPhysical.Application
