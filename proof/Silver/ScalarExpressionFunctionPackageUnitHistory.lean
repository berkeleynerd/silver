module

public import Silver.ScalarExpressionFunctionPackageFold
public import Silver.ApplicationPackageBodyHistory

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages ApplicationUnits ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageExportRows
open ApplicationAdmission (BodyResult)

/-- The existing unit loop selects the new completion reader while retaining
the original call-free private-state declaration and package-footer readers. -/
def mixedUnitCalls (reader : BooleanElaboration.Native.Reader) (expression : RunExpression)
    (routines : OrdinaryCalls) : UnitCalls := unitReaders reader (run expression routines)

/-- Histories obtained from the original package-unit loop. The routine rows
may select either ordinary bodies or expression bodies at their own cursors. -/
structure UnitHistory (reader : BooleanElaboration.Native.Reader) (expression : RunExpression)
    (routines : OrdinaryCalls) (sources : Bundle) (specification : SpecificationResult) (result : BodyResult) where
  entry : UnitState
  objects : List StateObject
  routinesStart : UnitState
  rows : List RoutineRead
  entered : startUnit (mixedUnitCalls reader expression routines) (sources.prefix .packageBody)
    specification.exports specification.info = .continued entry
  initial : StateEntry sources entry
  declarations : StateObjects (mixedUnitCalls reader expression routines) (sources.prefix .packageBody) entry objects routinesStart
  completions : RoutineHistory (mixedUnitCalls reader expression routines) (sources.prefix .packageBody) routinesStart rows result

private theorem rejected_start {calls text exports info result}
    (failed : startUnit calls text exports info = .returned result) : result.accepted = false := by
  dsimp only [startUnit] at failed
  split at failed
  · cases failed; rfl
  · split at failed
    · cases failed; rfl
    · contradiction

private theorem objects_routines {calls text before rows after}
    (history : StateObjects calls text before rows after) : after.phase = .routines := by
  induction history with
  | finished => rfl
  | added _ _ _ _ _ _ _ ih => exact ih

/-- Acceptance supplies the complete original object and routine histories;
there is no separate successful routine-parse or model-checking premise. -/
theorem original_unit_history (reader : BooleanElaboration.Native.Reader) (expression : RunExpression)
    (routines : OrdinaryCalls) (sources : Bundle) (valid : sources.Valid)
    {specification : SpecificationResult} {result : BodyResult} {fuel : Nat}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (specificationAccepted : specification.exports.position ≠ 0)
    (body : packageBodyFuel (mixedUnitCalls reader expression routines) fuel (sources.prefix .packageBody)
      specification.exports specification.info = some result) (accepted : result.accepted = true) :
    Nonempty (UnitHistory reader expression routines sources specification result) := by
  dsimp only [packageBodyFuel] at body
  split at body
  · rename_i failed returned
    cases body
    have rejected := rejected_start returned
    simp only [accepted, Bool.true_eq_false] at rejected
  · rename_i entry entered
    have initial := source_state_entry reader (run expression routines) sources valid
      specified specificationAccepted entered
    obtain ⟨objects, next, declarations, tail⟩ := unitExecution_state_objects (unitFuel_sound body) accepted initial.objects
    obtain ⟨rows, completions⟩ := unitExecution_routines tail accepted (objects_routines declarations)
    exact ⟨⟨entry, objects, next, rows, entered, initial, declarations, completions⟩⟩

private theorem start_preserves {calls text exports info entry}
    (entered : startUnit calls text exports info = .continued entry) :
    entry.info.completed = info.completed ∧ entry.info.units = info.units ∧ entry.info.exports = info.exports := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered; exact ⟨rfl, rfl, rfl⟩

private theorem objects_preserve {calls text before rows after}
    (history : StateObjects calls text before rows after) :
    after.info.completed = before.info.completed ∧ after.info.units = before.info.units ∧
      after.info.exports = before.info.exports := by
  induction history with
  | finished => exact ⟨rfl, rfl, rfl⟩
  | added _ _ _ _ _ _ _ ih => exact ih

private theorem objects_ioLoaded {calls text before rows after}
    (history : StateObjects calls text before rows after) : after.info.ioLoaded = before.info.ioLoaded := by
  induction history with
  | finished => rfl
  | added _ _ _ _ _ _ _ ih => exact ih

private theorem start_routine_tables {calls text exports info entry}
    (entered : startUnit calls text exports info = .continued entry) :
    entry.info.routines = info.routines ∧ entry.info.parameters = info.parameters := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered; exact ⟨rfl, rfl⟩

private theorem objects_routine_tables {calls text before rows after}
    (history : StateObjects calls text before rows after) :
    after.info.routines = before.info.routines ∧ after.info.parameters = before.info.parameters := by
  induction history with
  | finished => exact ⟨rfl, rfl⟩
  | added _ _ _ _ _ _ _ ih => exact ih

theorem UnitHistory.routine_start_tables {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result) :
    history.routinesStart.info.routines = specification.info.routines ∧
      history.routinesStart.info.parameters = specification.info.parameters := by
  have first := start_routine_tables history.entered
  have states := objects_routine_tables history.declarations
  exact ⟨states.1.trans first.1, states.2.trans first.2⟩

theorem UnitHistory.initial_units {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result) :
    history.routinesStart.info.units = sources.units :=
  (objects_preserve history.declarations).2.1.trans history.initial.units

/-- The empty callable prefix follows from the source specification and state
declaration loop, even when the specification already contains signatures. -/
theorem UnitHistory.initial_prefix {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (accepted : specification.exports.position ≠ 0) : PrefixFacts history.routinesStart.info {} .empty := by
  have first := (start_preserves history.entered).1
  have state := (objects_preserve history.declarations).1
  have positive : (readSpecification reader (sources.prefix .packageSpecification) {units := sources.units}).exports.position ≠ 0 := by
    rw [specified]
    exact accepted
  have spec := (specification_rows reader (sources.prefix .packageSpecification) {units := sources.units}
    positive).1.completed
  rw [specified] at spec
  exact PrefixFacts.initial _ (state.trans (first.trans spec))

/-- Enclosing unit identity and exported declarations survive the actual
mixed completion loop, rather than being assumed at the Main entry. -/
theorem UnitHistory.outer_metadata {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result) :
    result.info.units = specification.info.units ∧ result.info.exports = specification.info.exports := by
  have first := start_preserves history.entered
  have states := objects_preserve history.declarations
  have routines := source_outer_metadata (base := mixedUnitCalls reader expression routines) history.completions
  exact ⟨routines.1.trans (states.2.1.trans first.2.1), routines.2.trans (states.2.2.trans first.2.2)⟩

/-- The flag observed by the package report comes from the packed package
body's own context clauses, across all state rows and completed routines. -/
theorem UnitHistory.ioLoaded {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result) :
    let clauses := Names.readContext (sources.prefix .packageBody) (sources.units .packageBody).first 0 0
    result.info.ioLoaded = (clauses.ioWith || clauses.argumentsWith) := by
  have units := (start_preserves history.entered).2.1.symm.trans history.initial.units
  have entry := (startUnit_context history.entered).2
  change history.entry.info.ioLoaded =
    ((Names.readContext (sources.prefix .packageBody) (specification.info.units .packageBody).first 0 0).ioWith ||
      (Names.readContext (sources.prefix .packageBody) (specification.info.units .packageBody).first 0 0).argumentsWith) at entry
  rw [units] at entry
  have routines := source_outer_fields (base := mixedUnitCalls reader expression routines) history.completions
  exact routines.ioLoaded.trans ((objects_ioLoaded history.declarations).trans entry)

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
