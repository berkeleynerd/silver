module

public import Silver.ProtectedEdgeReading
public import Silver.ProtectedEdgeCatalog

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ApplicationPackageBodies ProtectedObjects

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

attribute [local irreducible] fullMainScan packageDeclarations metadata

private theorem library_prefix (reading : Reading ctx sources) :
    Locking.CatalogPrefix reading.program.body.info reading.metadata := by
  obtain ⟨_, _, owner, scope, routines, _⟩ := reading.metadata_source
  refine ⟨owner, scope, ?_, ?_⟩
  · rw [routines, PackageBindings.completeMetadata_count reading.program.complete]
    exact Nat.le_refl _
  · intro id _ _
    rw [PackageBindings.Metadata.routineAt, PackageBindings.Metadata.routineAt, routines]

/-- The source-defined graph for acquisition propagation. It includes
every library procedure statement and every selected whole getter in the
actual Main and ordinary body readings, including output initializers.
It does not rely on a successful execution or an ALI reachability claim. -/
inductive acquisitionEdge (reading : Reading ctx sources) : Locking.Caller → Nat → Prop
  | main {id} (site : Locking.MainSite reading.original.main.original id) :
      acquisitionEdge reading .main id
  | ordinary {row : RoutineRead} (member : row ∈ reading.program.sourceSuffix.rows)
      {i : OrdinaryRuntime.Installation} {env : Statements.Environment} {id}
      (source : i.Original ctx.physical.toPhysicalWorkers (.packed sources .packageBody)
        (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength reading.represented)
          ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
        (ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) (bodyLength reading.represented)
          ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
        row.before.globals row.before.info (sources.prefix .packageSpecification) reading.program.specification
        reading.original.inventory.specified.seeds env row.result)
      (site : Locking.OrdinarySite source id) :
      acquisitionEdge reading (.routine row.result.info.completed) id

/-- A syntactic edge to the singleton or to an earlier acquiring wrapper
forces the exact bit rechecked by the final Main footer. Iterating this
one-step result handles any number of ordinary procedure wrappers. -/
theorem acquisition_closure (reading : Reading ctx sources) :
    ∀ caller id, reading.acquisitionEdge caller id →
      (Locking.holds reading.metadata (.routine id) = true ∨
        (reading.metadata.routineAt id).acquiresProtected = true) →
      (match caller with
       | .main => reading.metadata.mainAcquiresProtected
       | .routine owner => (reading.metadata.routineAt owner).acquiresProtected) = true := by
  intro caller id edge acquired
  cases edge with
  | main site =>
    change reading.metadata.mainAcquiresProtected = true
    rw [reading.metadata_source.2.1]
    have trace := Classical.choose_spec reading.original.main.original.sites
    rcases site with called | member
    · apply trace.procedure_flag called
      exact Locking.CatalogPrefix.acquiring reading.library_prefix reading.metadata_complete rfl acquired
    · exact trace.getter_flag member
  | @ordinary row member i env id source site =>
    let file := OriginalFile.packed sources .packageBody
    let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
    let base := PackageReaders.unitCalls file (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
    have view := Locking.catalog_prefixes (base := base)
      (expression := MainPhysical.expression file) (calls := calls)
      reading.program.sourceSuffix.completions reading.library_prefix row member
    have outside := reading.original.inventory.routineSource.outside row member
    have room := (reading.program.sourceSuffix.completions.readings row member).2.1
    change (reading.metadata.routineAt row.result.info.completed).acquiresProtected = true
    rw [(reading.installed_ordinary_row member).2.2]
    apply Locking.installation_flag source outside room site
    intro h kind
    refine Locking.CatalogPrefix.acquiring (catalog := h.catalog) view reading.metadata_complete ?_ acquired
    change h.inAction = false at outside
    change (!h.inAction && decide (h.item.kind = .procedure)) = true
    rw [outside, decide_eq_true kind]
    rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
