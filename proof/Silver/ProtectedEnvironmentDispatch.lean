module

public import Silver.ProtectedEnvironmentRows

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading.ActionTable
open Packages ProtectedObjects EnvironmentTrace Occurrence Occurrence.Mixed
open ExpressionFunctions ExpressionFunctions.PackageNative
open ApplicationPackageBodies ApplicationPackageDeclarations

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {reading : Reading ctx sources}

/-- Extend the execution argument at exactly one source completion. Earlier
slots keep their witnesses. A new function installs no procedure. A new
procedure invokes only the already-constructed environment, including when
the getter appears in an output assignment before the first statement. -/
theorem Procedures.step {table : reading.ActionTable} {p lib row rows next after}
    (procedures : table.Procedures lib) (prior : reading.PriorTo p lib (row :: rows))
    (source : reading.libraryRow row p lib next after)
    (kept : p.routines <+: reading.original.inventory.functions.routines)
    (later : KeepsActions after reading.original.inventory.library)
    (edges : reading.WrapperEdges) :
    table.Procedures after := by
  have member : row ∈ reading.program.sourceSuffix.rows := by
    obtain ⟨_, same, _⟩ := prior
    rw [same]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨typedHeader, schema, scope, position, outside⟩ := row_domain source member
  have original := source.source
  dsimp only at original
  intro caller id before args world observed entry edge fits found permitted typed invoked
  by_cases last : id = lib.environment.signatures.length + 1
  · have identity := last.trans position.symm
    clear last
    subst id
    split at original
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, installed, _⟩ := original
      rw [installed] at found
      simp only [PackageFunction.extend, RoutineLibrary.nextProcedure, position, ↓reduceIte, reduceCtorEq] at found
    · obtain ⟨i, installation, _, installed, reached⟩ := original
      let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, lib⟩
      let h := ExpressionFunctions.packageHeader reading.fileOf.prefixBytes row.before.globals row.before.info
      let body := i.body reading.fileOf reading.declarationOf h reading.original.inventory.specified.seeds env row.result
      have slot : body.procedureEntry row.before.info.stateSchema = some entry := by
        rw [installed] at found
        rw [position, Mixed.PackageBody.Body.extend_entry] at found
        exact found
      have active : row.result.info.completed ≤ after.environment.signatures.length := by
        rw [installed, position]
        exact (ActionRuntime.Slot.install lib row.before.info.stateSchema body).active
      have final := (later.procedures _ active).trans found
      have entryInfo : ArgumentsFit body.signature.inputTypes args ∧
          body.dispatch row.before.info.stateSchema world before args = some (observed.store, observed.returned) := by
        cases kind : body.signature with
        | function => simp only [Mixed.PackageBody.Body.procedureEntry, kind, reduceCtorEq] at slot
        | procedure sig =>
          rw [Mixed.PackageBody.Body.procedureEntry, kind] at slot
          cases Option.some.inj slot
          exact ⟨typed, invoked⟩
      have fit : row.before.info.stateSchema.Fits before := schema.symm ▸ fits
      have ran : body.run world before args = some (observed.store, observed.returned) :=
        (reached world permitted before fit args entryInfo.1).trans
          (congrArg some (Mixed.PackageBody.Body.dispatch_total entryInfo.2).symm)
      have callable : ProcedureCall.Callable env row.before.info.stateSchema :=
        ⟨ScalarProcedures.LocalTable.empty_valid, source.prior.typed, source.prior.localOn.footprints,
          source.prior.validProcedures⟩
      have valid : row.before.info.stateSchema.Valid := schema.symm ▸ reading.schema_valid
      obtain ⟨visits, order, each⟩ := wrapper_order (observed := observed)
        installation typedHeader valid source.prior callable permitted fit entryInfo.1 ran (edges member installation)
      rw [schema, scope] at each
      obtain ⟨actions, expanded⟩ := procedures.expand reading.original.inventory.ready kept each
      exact ⟨actions, .wrapper edge outside
        ⟨row, rows, p, lib, i, entry, prior, rfl, installation, final, slot, invoked, ran, order⟩ expanded⟩
  · have previous : lib.procedureAt id = some entry := by
      split at original
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, installed, _⟩ := original
        rw [installed] at found
        simpa only [PackageFunction.extend, RoutineLibrary.nextProcedure, last, ↓reduceIte] using found
      · obtain ⟨_, _, _, installed, _⟩ := original
        rw [installed] at found
        simpa only [Mixed.PackageBody.Body.extend, RoutineLibrary.nextProcedure, last, ↓reduceIte] using found
    exact procedures edge fits previous permitted typed invoked

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading.ActionTable
