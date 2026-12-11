module

public import Silver.ApplicationAssurance
public import Silver.PackageSummaryLibrarySafety

@[expose] public section

/-! The application consumer for original initializer phases and conservative native
effect summaries. The checked library covers every inferred effect; Main retains
its full checker, source syntax and operational semantics. Original-source
construction is a separate obligation, not a premise supplied by program authors. -/
namespace Silver.Packages

theorem checkSummaryLibraryFrom_sameValidity {schema : StateSchema} {initial final : RoutineLibrary}
    {entries : List SummaryRoutineEntry} (previous : initial.environment.SameValidity)
    (checked : checkSummaryLibraryFrom schema initial entries = some final) : final.environment.SameValidity := by
  induction entries generalizing initial with
  | nil => cases Option.some.inj checked; exact previous
  | cons entry rest ih =>
    simp only [checkSummaryLibraryFrom, Option.bind_eq_some_iff] at checked
    obtain ⟨next, first, remaining⟩ := checked
    obtain ⟨_, _, _, _, inferred, _, rfl⟩ := entry.check_success first
    exact ih (previous.append inferred) remaining

/-- Every installed scalar procedure of the original summary library executes
the same definition and returns the same private state, formal outputs and
event list as the application adapter. Empty formals still return success. -/
def RoutineLibrary.RetainedProcedures (library : RoutineLibrary) : Prop :=
  ∀ identity signature, lookupRoutine library.environment.signatures identity = some (.procedure signature) →
    ∃ entry, library.procedureAt identity = some entry ∧ entry.signature = signature ∧
      ∀ world globals inputs, entry.run world globals inputs =
        some (Applications.scalarProcedureReturn (library.environment.procedures identity world globals inputs))

theorem buildSummaryLibraryFrom_procedures (initial : RoutineLibrary) (previous : initial.RetainedProcedures)
    (entries : List SummaryRoutineEntry) : (buildSummaryLibraryFrom initial entries).RetainedProcedures := by
  induction entries generalizing initial with
  | nil => exact previous
  | cons first rest ih =>
    apply ih
    intro identity signature found
    let definition := first.routine.definition
    change lookupRoutine (initial.environment.signatures ++ [definition.signature]) identity = some (.procedure signature) at found
    rcases lookupRoutine_append found with ⟨old, known⟩ | ⟨position, kind⟩
    · have before : identity ≠ initial.environment.signatures.length + 1 := by omega
      obtain ⟨entry, installed, typed, returns⟩ := previous _ _ known
      refine ⟨entry, ?_, typed, ?_⟩
      · simpa only [SummaryRoutineEntry.extend, RoutineLibrary.nextProcedure, before, ↓reduceIte] using installed
      · intro world globals inputs
        simpa only [SummaryRoutineEntry.extend, SharedEnvironment.append, before, ↓reduceIte] using returns world globals inputs
    · have procedure : definition.signature = .procedure signature := kind.symm
      let entry : ProcedureEntry := {
        signature := signature, effects := first.effects, summary := ⟨false, false⟩
        run := fun world globals inputs =>
          let (out, values) := definition.execute initial.environment world globals inputs
          some (out, ⟨values, []⟩) }
      refine ⟨entry, ?_, rfl, ?_⟩
      · change initial.nextProcedure (definition.procedureEntry initial.environment first.effects) identity = some entry
        simp only [RoutineLibrary.nextProcedure, position, ↓reduceIte, RoutineDefinition.procedureEntry, procedure, entry]
      · intro world globals inputs
        change entry.run world globals inputs = some (Applications.scalarProcedureReturn
          ((initial.environment.append definition).procedures identity world globals inputs))
        simp only [SharedEnvironment.append, position, ↓reduceIte, procedure, entry, Applications.scalarProcedureReturn] <;>
          cases definition.execute initial.environment world globals inputs <;> rfl

theorem buildSummaryLibrary_procedures (entries : List SummaryRoutineEntry) :
    (buildSummaryLibrary entries).RetainedProcedures :=
  buildSummaryLibraryFrom_procedures .empty (by
    intro identity signature found
    simp [RoutineLibrary.empty, SharedEnvironment.empty, lookupRoutine] at found) entries

end Silver.Packages

namespace Silver.Applications
open Bindings Compose Predicate PathFacts
open ScalarFunctions (Frame)
open Packages (StateSchema SummaryRoutineEntry RoutineLibrary)

/-- A translated Main package identity reaches the original scalar procedure
at this world, with its private writes, formal copy-back values and trace. -/
def Environment.InstalledAt (environment : Environment) (library : RoutineLibrary) (schema : StateSchema)
    (world : ScalarProcedures.World) : Prop :=
  ∀ identity signature, Packages.lookupRoutine environment.packages.signatures identity = some (.procedure signature) →
    ∃ entry, library.procedureAt identity = some entry ∧ entry.signature = signature ∧ entry.Valid schema ∧
      ∀ globals inputs, entry.run world globals inputs =
        some (environment.invokeProcedure world globals (environment.packageProcedureId identity) inputs)

theorem Environment.installedAt {environment : Environment} {library : RoutineLibrary} {schema : StateSchema}
    (same : environment.packages = library.environment) (retained : library.RetainedProcedures)
    (valid : library.ValidProcedures schema) (world : ScalarProcedures.World) : environment.InstalledAt library schema world := by
  intro identity signature found
  obtain ⟨entry, slot, typed, returns⟩ := retained identity signature (by simpa only [← same] using found)
  refine ⟨entry, slot, typed, valid identity entry slot, ?_⟩
  intro globals inputs
  rw [environment.packageProcedure_value found, same]
  exact returns world globals inputs

theorem summary_environmentFor_valid {schema : StateSchema} {entries : List SummaryRoutineEntry} {library : RoutineLibrary}
    {functions : ScalarFunctions.Environment} {procedures : ScalarProcedures.Environment}
    (schemaValid : schema.Valid) (forms : ∀ entry ∈ entries, entry.Form schema)
    (built : Packages.checkSummaryLibrary schema entries = some library)
    (functionValid : functions.Valid) (procedureValid : procedures.Valid) :
    (environmentFor functions procedures library).Valid schema := by
  have typed := (Packages.checkSummaryLibrary_sound schemaValid forms built).1
  have stable := Packages.checkSummaryLibraryFrom_sameValidity Packages.SharedEnvironment.empty_sameValidity built
  exact ⟨functionValid, procedureValid, typed.applicationTypes stable⟩

def summaryObligations (schema : StateSchema) (entries : List SummaryRoutineEntry) (environment : Environment)
    (shape : Shape) (analysis : Integer.Analysis) (before : Flow)
    (items : List Predicate.Statement) (booleans : Boolean.Analysis) : List Predicate.Obligation :=
  Packages.summaryLibraryObligationsFrom schema .empty entries ++
    Predicate.statementsObligations (signatures := environment.functionSignatures)
      (procedures := environment.procedureSignatures) shape analysis before items booleans

theorem summary_obligations_discharge {schema : StateSchema} {entries : List SummaryRoutineEntry} {library : RoutineLibrary}
    {environment : Environment} {shape : Shape} {analysis : Integer.Analysis} {before after : Flow}
    {items : List Predicate.Statement} {booleans : Boolean.Analysis}
    (built : Packages.checkSummaryLibrary schema entries = some library)
    (checked : Predicate.checkStatements (signatures := environment.functionSignatures)
      (procedures := environment.procedureSignatures) shape analysis before items booleans = some after) :
    Predicate.discharged (summaryObligations schema entries environment shape analysis before items booleans) = true := by
  rw [summaryObligations, Predicate.discharged_append,
    Packages.checkSummaryLibraryFrom_obligations_discharge built,
    Predicate.statements_obligations_discharge checked]
  rfl

theorem checked_summary_application_sound {schema : StateSchema} {entries : List SummaryRoutineEntry} {library : RoutineLibrary}
    {functions : ScalarFunctions.Environment} {procedures : ScalarProcedures.Environment}
    {shape : Shape} {before after : Flow} {hasArguments : Bool}
    {analysis : Integer.Analysis} {booleanAnalysis : Boolean.Analysis}
    {integers : Integer.Store} {booleans : Boolean.Store}
    {items : List Predicate.Statement} {input : Source} {values : Values} {valid rejected : Bool}
    (schemaValid : schema.Valid) (forms : ∀ entry ∈ entries, entry.Form schema)
    (built : Packages.checkSummaryLibrary schema entries = some library)
    (functionValid : functions.Valid) (procedureValid : procedures.Valid)
    (wellFormed : StatementsWellFormed hasArguments shape items booleanAnalysis)
    (checked : Predicate.checkStatements
      (signatures := (environmentFor functions procedures library).functionSignatures)
      (procedures := (environmentFor functions procedures library).procedureSignatures)
      shape analysis before items booleanAnalysis = some after)
    (state : Fits shape input values) (printable : Bindings.Printable input)
    (allowed : before.Allows valid input.length rejected integers)
    (declaredState : Integer.Fits analysis.declared integers) :
    Packages.SummaryRoutinesSafeFrom schema .empty entries ∧
      ExecutionSound schema shape analysis after input valid rejected
        (executeStatements (environmentFor functions procedures library) (Packages.initialState schema)
          input valid values items integers booleans)
        (checkedStatements (environmentFor functions procedures library) (Packages.initialState schema)
          input valid values items integers booleans) ∧
      Predicate.discharged (summaryObligations schema entries (environmentFor functions procedures library)
        shape analysis before items booleanAnalysis) = true := by
  have packageSound := Packages.checkSummaryLibrary_sound schemaValid forms built
  have certified := summary_environmentFor_valid schemaValid forms built functionValid procedureValid
  exact ⟨packageSound.2.2.1,
    statements_execution_sound (booleans := booleans) certified (Packages.initialState_fits schemaValid)
      wellFormed checked state printable allowed declaredState,
    summary_obligations_discharge built checked⟩

end Silver.Applications
