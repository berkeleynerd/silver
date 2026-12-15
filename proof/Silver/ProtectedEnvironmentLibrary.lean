module

public import Silver.ProtectedEnvironmentExpansion

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.OrdinaryRuntime
open ScalarFunctions.ExpressionFunctions

theorem LibraryHistory.snoc {w file calls decl text spec seeds p lib rows prior before row next after}
    (history : LibraryHistory w file calls decl text spec seeds p lib rows prior before)
    (current : LibraryRow w file calls decl text spec seeds row prior before next after) :
    LibraryHistory w file calls decl text spec seeds p lib (rows ++ [row]) next after := by
  induction history with
  | nil => exact .cons current (.nil _ _)
  | cons source _ ih => exact .cons source (ih current)

theorem Inventory.keeps_functions {w file calls decl text spec seeds p lib rows last final checks}
    (inventory : Inventory w file calls decl text spec seeds p lib rows last final checks) :
    p.routines <+: last.routines := by
  induction inventory with
  | nil => exact List.prefix_refl _
  | @cons p lib row rows next nextLib last final checks rest source _ ih =>
    suffices p.routines <+: next.routines from this.trans ih
    have selected := source.source
    dsimp only at selected
    split at selected
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, appended, _⟩ := selected
      rw [appended]
      exact ⟨[_], rfl⟩
    · obtain ⟨_, _, appended, _⟩ := selected
      rw [appended]
      exact ⟨[_], rfl⟩

end Silver.Packages.ProtectedObjects.OrdinaryRuntime

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
open Packages ProtectedObjects EnvironmentTrace ExpressionFunctions ExpressionFunctions.PackageNative
open Occurrence Occurrence.Mixed ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {reading : Reading ctx sources}

/-- A procedure present before the ordinary loop belongs to the protected
operation interval. There is no entry when the protected body is absent. -/
theorem initial_procedure (reading : Reading ctx sources) {id entry}
    (found : reading.original.inventory.initialLibrary.procedureAt id = some entry) :
    Locking.holds reading.metadata (.routine id) = true ∧
      reading.original.inventory.library.procedureAt id = some entry := by
  have route := reading.original.inventory.actionSource.original.route
  dsimp only at route
  rcases route with ⟨_, _, _, empty⟩ | ⟨_, _, _, _, _, ended, _, _, _, count, _, _, _, _, _, installed, prior⟩
  · rw [empty] at found
    contradiction
  obtain ⟨_, slot, _⟩ := installed.entriesLinked RoutineLibrary.empty_entriesLinked rfl _ _ found
  obtain ⟨positive, bound⟩ := lookupRoutine_before slot
  have active : id ≤ reading.original.inventory.initialLibrary.environment.signatures.length := by
    rw [prior.localOn.footprints.1, List.length_map]
    exact bound
  have limit : id ≤ ended.info.completed := by
    rw [prior.members, ApplicationPackageCalls.completedEnvironment, List.length_map, List.length_take] at bound
    exact Nat.le_trans bound (Nat.min_le_left _ _)
  have scope := reading.metadata_source.2.2.2.1.trans reading.program.action_boundary.2.2.1
  exact ⟨decide_eq_true ⟨positive, by rw [scope, ← count]; exact limit⟩,
    (reading.original.inventory.routineSource.keepsActions.procedures id active).trans found⟩

namespace ActionTable

/-- This property is extended by each ordinary completion. The quantified
entry must actually run with the arguments and world of this visit. -/
def Procedures (table : reading.ActionTable) (lib : RoutineLibrary) : Prop :=
  ∀ {caller id before args world} {observed : Observation} {entry : ProcedureEntry},
    Locking.Direct reading.metadata caller id → reading.program.body.info.stateSchema.Fits before →
    lib.procedureAt id = some entry → ScalarProcedures.World.Fits world →
    ArgumentsFit (ScalarProcedures.inputTypes entry.signature.formals) args →
    entry.run world before args = some (observed.store, observed.returned) →
    ∃ actions, table.Expansion caller [.procedure id before args world observed] actions

theorem initial (table : reading.ActionTable) : table.Procedures reading.original.inventory.initialLibrary := by
  intro caller id before args world observed entry edge fits found permitted typed ran
  obtain ⟨locked, installed⟩ := reading.initial_procedure found
  obtain ⟨_, actual⟩ := table.acquire_procedure (observed := observed) edge locked fits installed permitted typed ran
  exact ⟨_, .action actual⟩

/-- Use this exact prefix for procedure dispatch. The scalar getter slot is
unchanged in the complete function table, which may also include Main locals. -/
theorem Procedures.expand {table : reading.ActionTable} {lib p last caller visits}
    (procedures : table.Procedures lib)
    (ready : PrefixFacts reading.program.body.info last reading.original.inventory.library)
    (kept : Prefix.routines p <+: last.routines)
    (each : ∀ v ∈ visits, Reached p lib reading.program.body.info.stateSchema
      reading.metadata.protectedRoutineCount reading.metadata caller v) :
    ∃ actions, table.Expansion caller visits actions := by
  apply expansion_list
  intro v member
  cases each v member with
  | procedure edge fits found permitted typed ran => exact procedures edge fits found permitted typed ran
  | getter edge positive locked fits found typed ran =>
    have bound := (List.getElem?_eq_some_iff.mp found).1
    have selected := (List.prefix_iff_getElem?.mp kept _ bound).trans (List.getElem?_eq_getElem bound).symm
    obtain ⟨_, actual⟩ := table.acquire_getter ready edge positive locked fits (selected.trans found) typed ran
    exact ⟨_, .action actual⟩

end ActionTable
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
