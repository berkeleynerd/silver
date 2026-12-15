module

public import Silver.ProtectedEnvironmentActions
public import Silver.ProtectedEnvironmentWrapper

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
open Packages ProtectedObjects EnvironmentTrace ExpressionFunctions ExpressionFunctions.PackageNative
open Occurrence Occurrence.Mixed ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {reading : Reading ctx sources}

/-- An installation must be reached in the ordinary suffix of this
reading, starting at its actual protected prefix. -/
def PriorTo (reading : Reading ctx sources) (p : Prefix) (library : RoutineLibrary) (rest : List RoutineRead) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let decl := ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  ∃ earlier, reading.program.sourceSuffix.rows = earlier ++ rest ∧
    OrdinaryRuntime.LibraryHistory ctx.physical.toPhysicalWorkers file calls decl
      (sources.prefix .packageSpecification) reading.program.specification reading.original.inventory.specified.seeds
      reading.original.inventory.initialPrefix reading.original.inventory.initialLibrary earlier p library

/-- Witness the actual row and adapter, including prefix bindings, the
ordinal, source execution and all immediate calls in evaluation order. -/
def Wrapper (reading : Reading ctx sources) (id : Nat) (before : Frame) (args : List Value)
    (world : World) (observed : Observation) (visits : List Visit) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let decl := ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let seeds := reading.original.inventory.specified.seeds
  ∃ (row : RoutineRead) (rest : List RoutineRead) (p : Prefix) (lib : RoutineLibrary) (i : OrdinaryRuntime.Installation) (entry : ProcedureEntry),
    let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, lib⟩
    let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
    let body := i.body file decl h seeds env row.result
    reading.PriorTo p lib (row :: rest) ∧ row.result.info.completed = id ∧
    i.Original ctx.physical.toPhysicalWorkers file calls decl row.before.globals row.before.info
      (sources.prefix .packageSpecification) reading.program.specification seeds env row.result ∧
    reading.original.inventory.library.procedureAt id = some entry ∧
    body.procedureEntry row.before.info.stateSchema = some entry ∧
    entry.run world before args = some (observed.store, observed.returned) ∧
    body.run world before args = some (observed.store, observed.returned) ∧
    WrapperOrder i file decl h seeds env row.before.info.stateSchema reading.metadata id world before args observed visits

namespace ActionTable

/-- Replace each reached wrapper in place by its own execution. An
acquisition is a leaf, and concatenation returns to the same caller.
Ordinary calls can contribute zero acquisitions only by expanding their
entire prefix and body. -/
inductive Expansion (table : reading.ActionTable) : Locking.Caller → List Visit → List Acquisition → Prop
  | empty (caller) : Expansion table caller [] []
  | action {caller visit a} (actual : table.Acquired caller visit a) : Expansion table caller [visit] [a]
  | wrapper {caller id before args world observed visits actions}
      (edge : Locking.Direct reading.metadata caller id)
      (outside : Locking.holds reading.metadata (.routine id) = false)
      (source : reading.Wrapper id before args world observed visits)
      (nested : Expansion table (.routine id) visits actions) :
      Expansion table caller [.procedure id before args world observed] actions
  | append {caller first later front back}
      (head : Expansion table caller first front) (tail : Expansion table caller later back) :
      Expansion table caller (first ++ later) (front ++ back)

theorem expansion_list {table : reading.ActionTable} {caller visits}
    (each : ∀ v ∈ visits, ∃ actions, table.Expansion caller [v] actions) :
    ∃ actions, table.Expansion caller visits actions := by
  induction visits with
  | nil => exact ⟨[], .empty _⟩
  | cons v vs ih =>
    obtain ⟨_, first⟩ := each v List.mem_cons_self
    obtain ⟨_, rest⟩ := ih (fun w member => each w (List.mem_cons_of_mem _ member))
    exact ⟨_, .append first rest⟩

/-- For every actual acquisition the active priority is inherited along
actual caller edges. Entering the action raises it to the Linux ceiling,
and the action cannot acquire another lock. -/
theorem Expansion.safe {table : reading.ActionTable} {caller visits actions priority}
    (trace : table.Expansion caller visits actions)
    (active : Locking.ActivePriority 48 97 reading.metadata caller priority) :
    ∀ a ∈ actions, ∃ visit, table.Acquired a.caller visit a ∧
      Locking.ActivePriority 48 97 reading.metadata a.caller 48 ∧
      Locking.ActivePriority 48 97 reading.metadata (.routine a.request.identity) 97 ∧
      ∀ next, ¬Locking.Direct reading.metadata (.routine a.request.identity) next := by
  induction trace generalizing priority with
  | empty => simp
  | action actual =>
    intro a member
    cases List.mem_singleton.mp member
    have held := (table.locked_iff _).mpr (by obtain ⟨body, found, _⟩ := actual.site; exact ⟨body, found⟩)
    obtain ⟨_, raised, closed⟩ := reading.linux_priority_at_acquisition active actual.edge held
    have base := active.value reading.metadata_complete
    rw [(Locking.direct_invariant reading.metadata_complete actual.edge).2.2.1] at base
    change priority = 48 at base
    rw [actual.owner]
    exact ⟨_, actual, base ▸ active, raised, closed⟩
  | wrapper edge _ _ _ ih => exact ih (.call edge active)
  | append _ _ first later =>
    intro a member
    exact (List.mem_append.mp member).elim (first active a) (later active a)

end ActionTable
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
