module

public import Silver.ProtectedActionLibrary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionRuntime
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ActionSource

theorem completion_starts {step text before info rows final first}
    (history : BodyFrame.Completions step text before info rows final)
    (started : first ≤ before.position) : ∀ row ∈ rows, first ≤ row.before.position := by
  induction history with
  | done => simp
  | rejected => simp
  | next inside moved _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | old
    · exact started
    · exact ih (Nat.le_trans started (Nat.le_of_lt moved)) row old

def Installation.nextLibrary (i : Installation) (file : OriginalFile) (calls : Completion.Calls)
    (row : BodyFrame.OperationRow) (seeds : List ConstantSeed) (p : Prefix) (library : RoutineLibrary) : RoutineLibrary :=
  (i.body file calls (packageHeader file.prefixBytes row.before row.info) seeds
    ⟨p, ScalarProcedures.LocalTable.empty, library⟩ row.result).extend row.info.stateSchema library

def Installation.nextPrefix (i : Installation) (file : OriginalFile) (calls : Completion.Calls)
    (row : BodyFrame.OperationRow) (seeds : List ConstantSeed) (p : Prefix) (library : RoutineLibrary) : Prefix :=
  p.appendRoutine (ordinarySlot (i.nextLibrary file calls row seeds p library)
    row.result.info row.result.info.completed)

/-- One source installation for each actual protected completion row, in
its original order. Every later initializer and block uses precisely the
callable environments installed by the preceding rows. -/
inductive LibraryHistory (file : OriginalFile) (calls : Completion.Calls) (declarationCalls : OrdinaryCalls)
    (specText : Silver.Source) (specResult : SpecificationResult) (seeds : List ConstantSeed) :
    Prefix → RoutineLibrary → List BodyFrame.OperationRow → Prefix → RoutineLibrary → Prop
  | nil (p library) : LibraryHistory file calls declarationCalls specText specResult seeds p library [] p library
  | cons {p library row rows finalP finalLibrary} (i : Installation)
      (source : i.Original file calls declarationCalls row specText specResult seeds
        ⟨p, ScalarProcedures.LocalTable.empty, library⟩)
      (checked : CheckedAction row.info.stateSchema
        (i.body file calls (packageHeader file.prefixBytes row.before row.info) seeds
          ⟨p, ScalarProcedures.LocalTable.empty, library⟩ row.result))
      (later : LibraryHistory file calls declarationCalls specText specResult seeds
        (i.nextPrefix file calls row seeds p library) (i.nextLibrary file calls row seeds p library)
        rows finalP finalLibrary) :
      LibraryHistory file calls declarationCalls specText specResult seeds p library (row :: rows) finalP finalLibrary

/-- The actual terminating protected-body loop constructs the semantic
prefix. A rejected row cannot be hidden in an accepted history, and no safe
callable prefix is assumed beyond the one already built before this loop. -/
theorem completion_library {file : OriginalFile} {length reader cells base expression before info rows final}
    {specText : Silver.Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : BodyFrame.Completions
      (Completion.step expression (PackageReaders.completionCalls file length reader cells base))
      file.prefixBytes before info rows final)
    (positive : final.globals.position ≠ 0)
    (sources : ∀ row ∈ rows,
      RoutineSources specText specResult.exports.scalarNames file.prefixBytes row.before row.info)
    (starts : ∀ row ∈ rows, file.first ≤ row.before.position)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (prior : PrefixFacts info p library) (noLocals : p.locals = []) :
    ∃ finalP finalLibrary,
      LibraryHistory file (PackageReaders.completionCalls file length reader cells base)
        (PackageBody.ordinaryCalls file length reader cells base) specText specResult specified.seeds
        p library rows finalP finalLibrary ∧
      PrefixFacts final.info finalP finalLibrary ∧ finalP.locals = [] := by
  induction history generalizing p library with
  | done => exact ⟨p, library, .nil p library, prior, noLocals⟩
  | rejected => exact False.elim (positive rfl)
  | @next before info rows final inside moved later ih =>
    let calls := PackageReaders.completionCalls file length reader cells base
    let row : BodyFrame.OperationRow := ⟨before, info, (Completion.step expression calls).read file.prefixBytes before info⟩
    have operation : Completion.Operation expression calls file.prefixBytes row :=
      Completion.operation_of_row inside rfl moved
    obtain ⟨i, source, checked, ready, _⟩ := physical_library specified acceptedSpec specValid specTyped valid size
      (sources row List.mem_cons_self) operation schemaValid prior noLocals (starts row List.mem_cons_self)
    have live : (Completion.run expression calls file.prefixBytes before info).globals.position ≠ 0 :=
      Nat.ne_of_gt (Nat.zero_lt_of_lt moved)
    have states := (Completion.accepted_tables live).2.2.1
    have nextSchema : row.result.info.stateSchema.Valid := by
      change (Completion.run expression calls file.prefixBytes before info).info.stateSchema.Valid
      rw [state_schema_equal states]
      exact schemaValid
    have nextEmpty : (i.nextPrefix file calls row specified.seeds p library).locals = [] := noLocals
    obtain ⟨finalP, finalLibrary, rest, facts, empty⟩ := ih positive
      (fun row member => sources row (List.mem_cons_of_mem _ member))
      (fun row member => starts row (List.mem_cons_of_mem _ member)) nextSchema ready nextEmpty
    exact ⟨finalP, finalLibrary, .cons i source checked rest, facts, empty⟩

end Silver.Packages.ProtectedObjects.ActionRuntime
