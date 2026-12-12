module

public import Silver.ProtectedActionAssociation
public import Silver.ProtectedActionRowAssociation
public import Silver.ScalarInitializerCurrentTools

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed
open ExpressionFunctions ExpressionFunctions.PackageNative
open ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageBodies
open ProtectedObjects

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

/-- Use the metadata rechecked *after* Main has contributed its direct callees. -/
def metadata (reading : Reading ctx sources) : PackageBindings.Metadata :=
  (ctx.answer sources reading.represented).packageInfo

attribute [local irreducible] ApplicationAdmission.Native.analyzeBody fullMainScan packageDeclarations

theorem metadata_complete (reading : Reading ctx sources) :
    PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ reading.metadata = true := by
  have accepted := reading.accepted
  unfold metadata
  rw [Context.answer, ApplicationAdmission.Native.analyzeBody_meaning] at accepted ⊢
  simp only [Context.locals, ApplicationNative.Locals.set_get_same] at accepted ⊢
  exact (analyzeApplication_post reading.represented accepted).2.2.2.1

/-- The Main footer contributes its own declarations and executable calls.
It keeps all package routine rows, all state cells and the lock boundary. -/
theorem metadata_source (reading : Reading ctx sources) :
    let info := reading.program.body.info
    let start := packageBody sources (packageDeclarations (bodyHelpers ctx.imports.main)
      sources reading.program.specification.exports info)
    let scan := fullMainScan (.packed sources .mainBody) start info
    reading.metadata.mainDirectCallees = PackageBindings.unionCallees start.state.directCallees scan.directCallees ∧
    reading.metadata.mainAcquiresProtected = scan.acquiresProtected ∧
    reading.metadata.protectedObject = info.protectedObject ∧
    reading.metadata.protectedRoutineCount = info.protectedRoutineCount ∧
    reading.metadata.routines = info.routines ∧ reading.metadata.states = info.states := by
  unfold metadata
  rw [congrArg AnalysisResult.packageInfo reading.original.completed.returned]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A source row, its check list and its installed adapter occupy the very
same one-based ordinal, even after adding ordinary declarations and Main. -/
structure ActionEntry (reading : Reading ctx sources) (id : Nat) (row : BodyFrame.OperationRow)
    (body : Mixed.PackageBody.Body) (checks : List Predicate.Check) : Prop where
  ordinal : row.result.info.completed = id
  finalRow : reading.metadata.routineAt id = row.result.info.routineAt id
  original :
    let file := OriginalFile.packed sources .packageBody
    ActionRuntime.FromRow file
      (PackageReaders.completionCalls file (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      (ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      (sources.prefix .packageSpecification) reading.program.specification
      reading.original.inventory.specified.seeds row body checks
  checked : CheckedAction reading.program.specification.info.stateSchema body
  installed : ActionRuntime.Slot reading.original.inventory.library reading.program.specification.info.stateSchema id body

/-- The operation rows are those selected by the actual protected-body loop,
starting at the checked protected entry. The ordinary branch is empty. -/
def OriginalRows (reading : Reading ctx sources) (rows : List BodyFrame.OperationRow) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let text := sources.prefix .packageBody
  let outer := reading.program.actionOuter
  (outer.info.protectedObject = {} ∧ rows = []) ∨
    ∃ saved inner ended,
      BodyFrame.Entry text outer.globals outer.info saved inner ∧
      BodyFrame.Completions (Completion.step (MainPhysical.expression file) calls) text inner saved rows ended ∧
      ended.globals.position ≠ 0 ∧
      reading.program.history.before.info =
        {ended.info with protectedBodyEnd := BodyFrame.footerName text ended.globals.position} ∧
      ActionRuntime.Inventory file calls
        (ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
          ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
        (sources.prefix .packageSpecification) reading.program.specification reading.original.inventory.specified.seeds
        {} .empty rows reading.original.inventory.initialPrefix reading.original.inventory.initialLibrary
        reading.original.inventory.actions

structure ActionTable (reading : Reading ctx sources) where
  rows : List BodyFrame.OperationRow
  operations : List Mixed.PackageBody.Body
  groups : List (List Predicate.Check)
  source : reading.OriginalRows rows
  owner : reading.metadata.protectedObject = reading.program.specification.info.protectedObject
  count : rows.length = reading.program.specification.info.protectedRoutineCount
  boundary : operations.length = reading.metadata.protectedRoutineCount
  complete : operations.length = rows.length
  grouped : groups.length = rows.length
  inventory : groups.flatten = reading.original.inventory.actions
  summaries : operations.map ActionRuntime.summary <+: reading.original.inventory.library.effects
  entries : ∀ k body, operations[k]? = some body →
    ∃ row group, rows[k]? = some row ∧ groups[k]? = some group ∧ reading.ActionEntry (k + 1) row body group

/-- Reconstruct the source association from the retained inventory. No
independent operation list, component store, call reachability or metadata
validity premise is used. -/
theorem action_table (reading : Reading ctx sources) : Nonempty (ActionTable reading) := by
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let declarations := ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  obtain ⟨_, _, mainOwner, mainCount, routines, _⟩ := reading.metadata_source
  obtain ⟨outerOwner, bodyOwner, bodyCount, outerCount, retained⟩ := reading.program.action_boundary
  have owner := mainOwner.trans (bodyOwner.trans outerOwner)
  have scope := mainCount.trans bodyCount
  have initial := reading.original.inventory.actionSource.checked
  dsimp only at initial
  rcases initial with ⟨absent, _, _, empty⟩ | ⟨saved, inner, rows, ended, entry, history, live, footer, actions⟩
  · have zero := absent_count reading.metadata_complete (mainOwner.trans (bodyOwner.trans absent))
    exact ⟨⟨[], [], [], .inl ⟨absent, rfl⟩, owner,
      zero.symm.trans (scope.trans outerCount), zero.symm, rfl, rfl, empty.symm, by simp, by simp⟩⟩
  · have zero : saved.completed = 0 := entry.name ▸ entry.empty
    have sameScope : saved.protectedRoutineCount = reading.program.actionOuter.info.protectedRoutineCount :=
      entry.name ▸ rfl
    have accepted := history.accepted live (by rw [zero]; exact Nat.zero_le _)
    have count : rows.length = reading.program.actionOuter.info.protectedRoutineCount := by
      rw [accepted.2.1, zero, Nat.sub_zero, sameScope]
    have states : saved.states = reading.program.specification.info.states :=
      (show saved.states = reading.program.actionOuter.info.states from entry.name ▸ rfl).trans
        (reading.program.action_outer_source reading.valid).1
    have same (row : BodyFrame.OperationRow) (member : row ∈ rows) :
        row.info.stateSchema = reading.program.specification.info.stateSchema := by
      obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp member
      exact ApplicationPackageRoutineSources.state_schema_equal ((history.rowAt live k row found).1.trans states)
    have closed (row : BodyFrame.OperationRow) (member : row ∈ rows) (i : ActionRuntime.Installation) env
        (source : i.Original file calls declarations row (sources.prefix .packageSpecification)
          reading.program.specification reading.original.inventory.specified.seeds env) : actionCode i.code = true := by
      have original := reading.program.action_row_sources reading.valid entry history live row member
      obtain ⟨inside, selected, progress, _⟩ := accepted.2.2 row member
      have operation := Completion.operation_of_row inside selected progress
      have header := ActionSource.operation_header_source operation original.frame
      have starts := ActionRuntime.completion_starts history (reading.program.action_entry_first reading.valid entry)
      exact source.nonblocking (specification_prefix_valid sources reading.valid .packageBody)
        original header (starts row member)
    obtain ⟨_, operations, groups, complete, grouped, collected, summaries, slots⟩ := actions.associate same closed
    refine ⟨⟨rows, operations, groups, .inr ⟨saved, inner, ended, entry, history, live, footer, actions⟩,
      owner, count.trans outerCount, complete.trans (count.trans scope.symm), complete, grouped, collected, ?_, ?_⟩⟩
    · change reading.original.inventory.initialLibrary.effects = operations.map ActionRuntime.summary at summaries
      rw [← summaries]
      exact reading.original.inventory.routineSource.keepsActions.summaries
    intro k body found
    obtain ⟨checked, installed, row, group, read, recorded, source⟩ := slots k body found
    obtain ⟨_, _, ordinal, after⟩ := history.rowAt live k row read
    rw [zero, Nat.zero_add] at ordinal
    have active : k + 1 ≤ ended.info.completed := ordinal ▸ after.completed
    have present : k + 1 ≤ reading.program.history.before.info.completed := by
      rw [footer]
      exact active
    have finalRow : reading.metadata.routineAt (k + 1) = row.result.info.routineAt (k + 1) := by
      have sameRoutines : reading.metadata.routineAt (k + 1) = reading.program.body.info.routineAt (k + 1) := by
        rw [PackageBindings.Metadata.routineAt, PackageBindings.Metadata.routineAt, routines]
      rw [sameRoutines, retained _ (Nat.succ_pos k) present, footer]
      exact after.rows _ (Nat.succ_pos k) (Nat.le_of_eq ordinal.symm)
    change ActionRuntime.Slot _ _ (0 + k + 1) body at installed
    rw [Nat.zero_add] at installed
    exact ⟨row, group, read, recorded, ordinal, finalRow, source, checked,
      installed.keep reading.original.inventory.routineSource.keepsActions⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
