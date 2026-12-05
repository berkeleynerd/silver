module

public import Silver.ScalarInitializerSingleSourceAssurance
public import Silver.OriginalSourceTools

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single.SourceTools
open Compose Predicate

/-- The single-source driver calls the null-profile selector first. Only its
other branch calls the current output selector and verifies the fixed library. -/
noncomputable def accepts (text : Source) : Bool :=
  if Silver.accepts text then true else (physicalResults text).accepts

inductive Reading (text : Source) where
  | nullMain (member : Silver.Member text)
  | output (nonNull : Silver.accepts text = false) (admitted : (physicalResults text).accepts = true)
      (compilation : SelectedCompilation withinWorkBudget text (physicalResults text))

theorem read {text : Source} (accepted : accepts text = true) : Nonempty (Reading text) := by
  cases nullSelected : Silver.accepts text with
  | true => exact ⟨.nullMain (Silver.accepts_sound text nullSelected)⟩
  | false =>
    have output : (physicalResults text).accepts = true := by simpa only [accepts, nullSelected, Bool.false_eq_true, ↓reduceIte] using accepted
    obtain ⟨program, _⟩ := admitted_execution output
    exact ⟨.output nullSelected output program⟩

namespace Reading
variable {text : Source}

theorem accepted (reading : Reading text) : accepts text = true := by
  cases reading with
  | nullMain member => simp [accepts, Silver.accepts_complete text member]
  | output nonNull admitted _ => simpa only [accepts, nonNull, Bool.false_eq_true, ↓reduceIte] using admitted

theorem unique (one two : Reading text) : one = two := by
  cases one with
  | nullMain member =>
    cases two with
    | nullMain => rfl
    | output nonNull _ _ => simp [Silver.accepts_complete text member] at nonNull
  | output nonNull _ program =>
    cases two with
    | nullMain member => simp [Silver.accepts_complete text member] at nonNull
    | output _ _ other => cases program.unique other; rfl

noncomputable def checks : Reading text → List Predicate.Check
  | .nullMain _ => []
  | .output _ _ program => program.main.checks

noncomputable def effects (reading : Reading text) (raw : Arguments.Runtime.Arguments) : List Sequence.Effect :=
  match reading with
  | .nullMain _ => []
  | .output _ _ program => (program.runtime raw).effects

noncomputable def observe (reading : Reading text) (environment : Sequence.Environment) : Output.Runtime.ProcessResult :=
  Sequence.executeEffects environment.output 0 (reading.effects environment.arguments)

noncomputable def usesArguments : Reading text → Bool
  | .nullMain _ => false
  | .output _ _ _ => (physicalResults text).arguments

/-- The output selector's physical declaration and bounds-aware body belong
to the same reading that supplies the process trace. The null grammar has only
its single null statement. -/
structure SourceAssurance (reading : Reading text) : Prop where
  original : match reading with
    | .nullMain _ => True
    | .output _ _ program => program.SourceAssurance
  invalidArguments : reading.usesArguments = true → ∀ environment : Sequence.Environment,
    Arguments.Runtime.inputIsValid environment.arguments = false →
    let events := reading.effects environment.arguments
    Sequence.Effect.reject ∈ events ∧ NoOutput events ∧ reading.observe environment = ⟨1, []⟩

theorem sourceAssurance (reading : Reading text) : reading.SourceAssurance := by
  cases reading with
  | nullMain => exact ⟨True.intro, fun shell => False.elim (Bool.noConfusion shell)⟩
  | output _ _ program => exact ⟨program.sourceAssurance, program.invalid_arguments⟩

/-- A null-profile reading has no scalar calls. In the output branch the
same worker interpretation is used by the selected physical form and its callees. -/
def WorkerReads (reading : Reading text) (w : Occurrence.Mixed.ConditionNative.Reached.PhysicalWorkers) : Prop :=
  match reading with
  | .nullMain _ => True
  | .output _ _ program => program.WorkerReads w

theorem workerReads (reading : Reading text) (physical : Occurrence.Mixed.ConditionNative.Reached.PhysicalLibrary) :
    reading.WorkerReads physical.toPhysicalWorkers := by
  cases reading with
  | nullMain => trivial
  | output _ _ program => exact program.workerReads physical

theorem fragment (reading : Reading text) : ∀ check ∈ reading.checks, check.InFragment := by
  cases reading with
  | nullMain => intro _ none; cases none
  | output _ _ program => exact program.main.fragment

theorem specified (reading : Reading text) (environment : Sequence.Environment) :
    Sequence.TraceOutcome environment.output 0 (reading.effects environment.arguments) (reading.observe environment) :=
  Sequence.effects_execution_specified _ _ _

theorem healthy (reading : Reading text) (environment : Sequence.Environment) (ok : environment.Healthy) :
    let trace := reading.effects environment.arguments
    reading.observe environment = ⟨Sequence.expectedEffectStatus trace, Sequence.intendedEffectBytes trace⟩ := by
  cases reading with
  | nullMain => rfl
  | output _ _ program => exact program.healthy environment ok

end Reading
end Silver.ScalarFunctions.Initializers.MainPhysical.Single.SourceTools
