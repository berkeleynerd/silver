module

public import Silver.ProtectedEdgeOrdinary
public import Silver.ProtectedCurrentActions

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ApplicationPackageBodies ProtectedObjects

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

attribute [local irreducible] fullMainScan packageDeclarations metadata

/-- The body scan of this very Main supplies the potential edges in the
metadata returned by the accepted bundle, before any process input is fixed. -/
theorem main_edges (reading : Reading ctx sources) :
    Locking.BlockEdges reading.metadata .main reading.original.main.code := by
  have final : Locking.MaskEdges reading.metadata .main reading.metadata.mainDirectCallees :=
    fun _ edge => edge
  rw [reading.metadata_source.1] at final
  have body := Locking.block_edges (info := reading.metadata) (caller := .main)
    reading.original.main.original.masks
  exact ((body ScalarReadEffects.emptyRoutineSet_length).2 final.right).2

/-- Every ordinary completion's one-based ordinal and actual installed
routine row survive all later rows and Main's metadata update. -/
theorem installed_ordinary_row (reading : Reading ctx sources) {row : RoutineRead}
    (member : row ∈ reading.program.sourceSuffix.rows) :
    0 < row.result.info.completed ∧ row.result.info.completed ≤ reading.metadata.routines.length ∧
      reading.metadata.routineAt row.result.info.completed = row.result.info.routineAt row.result.info.completed := by
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let base := PackageReaders.unitCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  obtain ⟨positive, active, stored⟩ := Locking.ordinary_rows (base := base)
    (expression := MainPhysical.expression file) (calls := calls)
    reading.program.sourceSuffix.completions row member
  have routines := reading.metadata_source.2.2.2.2.1
  have kept : reading.metadata.routineAt row.result.info.completed =
      reading.program.body.info.routineAt row.result.info.completed := by
    rw [PackageBindings.Metadata.routineAt, PackageBindings.Metadata.routineAt, routines]
  exact ⟨positive, by rw [routines]; exact active, kept.trans stored⟩

private theorem routine_mask (reading : Reading ctx sources) {row : RoutineRead}
    (member : row ∈ reading.program.sourceSuffix.rows) :
    Locking.MaskEdges reading.metadata (.routine row.result.info.completed)
      (row.result.info.routineAt row.result.info.completed).directCallees := by
  obtain ⟨positive, active, stored⟩ := reading.installed_ordinary_row member
  intro id edge
  exact ⟨positive, active, by rw [stored]; exact edge⟩

/-- Every source-selected ordinary installation, reached or unused, uses
the same final graph as Main. The original prefix and the block are both
covered at the caller's own ordinal. -/
theorem ordinary_edges (reading : Reading ctx sources) {row : RoutineRead}
    (member : row ∈ reading.program.sourceSuffix.rows)
    {i : OrdinaryRuntime.Installation} {env : Statements.Environment}
    (source : i.Original ctx.physical.toPhysicalWorkers (.packed sources .packageBody)
      (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      (ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      row.before.globals row.before.info (sources.prefix .packageSpecification) reading.program.specification
      reading.original.inventory.specified.seeds env row.result) :
    (∀ output ∈ i.code.init.outputs, Locking.ExpressionEdges reading.metadata
      (.routine row.result.info.completed) output.input.value) ∧
      Locking.BlockEdges reading.metadata (.routine row.result.info.completed) i.code.statements :=
  Locking.installation_edges source (reading.original.inventory.routineSource.outside row member)
    (reading.program.sourceSuffix.completions.readings row member).2.1 (reading.routine_mask member)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
