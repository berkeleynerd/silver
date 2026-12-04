module

public import Silver.ScalarInitializerSingleSelectedExecution
public import Silver.ScalarInitializerMainReadingAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate Occurrence Occurrence.Mixed

namespace SelectedCompilation
variable {budget : Source → Bool} {text : Source} {result : PublicResults}

/-- The native form selector fixes the argument mode. Within that form, the
anchored declaration and statement readers fix the entire executable reading. -/
theorem unique (one two : SelectedCompilation budget text result) : one = two := by
  rcases one with ⟨form, selected, _, main, _, _⟩
  rcases two with ⟨other, chosen, _, second, _, _⟩
  cases selected.unique other chosen.accepted
  cases main.agree second
  rfl

/-- Main's declaration walk includes the checks of every local routine.
Its statement checker appends its path checks to that original inventory. -/
theorem discharge (reading : SelectedCompilation budget text result) :
    Semantics.discharge (reading.main.checks.map Predicate.Check.toObligation) = true ∧
      ∃ steps, steps ≤ reading.main.checks.length + 1 ∧
        Semantics.DischargeSteps (reading.main.checks.map Predicate.Check.toObligation) true steps := by
  have finished : Semantics.discharge (reading.main.checks.map Predicate.Check.toObligation) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    obtain ⟨check, found, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (reading.main.fragment check found)
  obtain ⟨steps, bound, completed⟩ := Semantics.discharge_terminates (reading.main.checks.map Predicate.Check.toObligation)
  rw [finished] at completed
  exact ⟨finished, steps, by simpa only [List.length_map] using bound, completed⟩

theorem run_isSome (reading : SelectedCompilation budget text result) (raw : Arguments.Runtime.Arguments) :
    (reading.main.run raw).isSome := by
  obtain ⟨_, _, reached, _⟩ := reading.main.execution raw
  rw [reached]
  rfl

noncomputable def runtime (reading : SelectedCompilation budget text result) (raw : Arguments.Runtime.Arguments) :
    Statements.Runtime := (reading.main.run raw).get (run_isSome reading raw)

theorem ran (reading : SelectedCompilation budget text result) (raw : Arguments.Runtime.Arguments) :
    reading.main.run raw = some (reading.runtime raw) := (Option.some_get _).symm

/-- These effects result from executing these declarations and the same Main
block for the supplied arguments. The output environment can fail on any write. -/
noncomputable def observe (reading : SelectedCompilation budget text result) (environment : Sequence.Environment) :
    Output.Runtime.ProcessResult :=
  Sequence.executeEffects environment.output 0 (reading.runtime environment.arguments).effects

theorem specified (reading : SelectedCompilation budget text result) (environment : Sequence.Environment) :
    Sequence.TraceOutcome environment.output 0 (reading.runtime environment.arguments).effects (reading.observe environment) :=
  Sequence.effects_execution_specified _ _ _

theorem invalid_arguments (reading : SelectedCompilation budget text result) (shell : result.arguments = true)
    (environment : Sequence.Environment) (invalid : Arguments.Runtime.inputIsValid environment.arguments = false) :
    let events := (reading.runtime environment.arguments).effects
    Sequence.Effect.reject ∈ events ∧ NoOutput events ∧ reading.observe environment = ⟨1, []⟩ := by
  have trace := reading.main.invalid_trace (reading.selection.arguments.symm.trans shell) invalid (reading.ran _)
  exact ⟨trace.1, trace.2, noOutput_rejected_effects _ trace.2 trace.1 _ _⟩

theorem healthy (reading : SelectedCompilation budget text result) (environment : Sequence.Environment) (ok : environment.Healthy) :
    let effects := (reading.runtime environment.arguments).effects
    reading.observe environment = ⟨Sequence.expectedEffectStatus effects, Sequence.intendedEffectBytes effects⟩ := by
  obtain ⟨_, answer, ran, executed⟩ := reading.main.execution environment.arguments
  have same := Option.some.inj ((reading.ran _).symm.trans ran)
  exact Sequence.healthy_effects _ ok _ (same.symm ▸ executed.fitted.effects)

end SelectedCompilation
end Silver.ScalarFunctions.Initializers.MainPhysical.Single
