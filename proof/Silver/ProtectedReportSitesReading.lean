module

public import Silver.ProtectedReportSitesMain

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
open Compose Predicate Packages PackageBindings Occurrence Occurrence.Mixed ExpressionFunctions
open ApplicationPackageBodies ApplicationAdmission ProtectedObjects ProtectedObjects.ReportSites MainWalk

set_option maxRecDepth 4096

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

def declarationSite (reading : Reading ctx sources) (q : DeclarationOwner) : Prop :=
  let main := reading.original.main
  q.InDeclarations (.packed sources .mainBody) reading.program.body.info
    (CurrentMain.headerCursor ctx.imports.main sources reading.program.specification.exports
      reading.program.body.info reading.original.inventory.functions) main.final main.option

def mainSite (reading : Reading ctx sources) (x : ReportSites.Target) : Prop :=
  reading.declarationSite (.main x) ∨ x.InBlock reading.original.main.code

def rowSite (reading : Reading ctx sources) (row : RoutineRead) (x : ReportSites.Target) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  x.InRow ctx.physical.toPhysicalWorkers file
    (PackageReaders.completionCalls file (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
    (ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
    (sources.prefix .packageSpecification) reading.program.specification
    reading.original.inventory.specified.seeds row

def site (reading : Reading ctx sources) (x : ReportSites.Target) : Locking.Caller → Prop
  | .main => reading.mainSite x
  | .routine owner => ∃ row ∈ reading.program.sourceSuffix.rows,
      owner = row.before.info.completed + 1 ∧ reading.rowSite row x

attribute [local irreducible] fullMainScan fromHeader packageDeclarations metadata

private theorem declarations (reading : Reading ctx sources) {q : DeclarationOwner}
    (site : reading.declarationSite q) :
    let read := packageDeclarations (bodyHelpers ctx.imports.main) sources
      reading.program.specification.exports reading.program.body.info
    q.Stored read.control := by
  have replay := reading.original.main.declarations.replay [] (reading.original.main.initialFit [])
  have physical : Cursor.state reading.original.main.final =
      packageDeclarations (bodyHelpers ctx.imports.main) sources
        reading.program.specification.exports reading.program.body.info := by
    simpa only [CurrentMain.headerCursor, packageDeclarations, Cursor.state] using replay.physical
  rw [← physical]
  exact DeclarationOwner.declarations_stored reading.original.main.declarations.path site

theorem local_recorded (reading : Reading ctx sources) {id op}
    (site : reading.declarationSite (.localProcedure id op)) :
    DeclarationOwner.LocalUse (ctx.answer sources reading.represented).mainProcedures id op := by
  rw [congrArg AnalysisResult.mainProcedures reading.original.completed.returned]
  exact reading.declarations site

theorem main_recorded (reading : Reading ctx sources) {x}
    (site : reading.mainSite x) :
    x.InFields (ctx.answer sources reading.represented).mainOwnDirectUses
      reading.metadata.mainDirectCallees := by
  rw [reading.metadata_source.1, congrArg AnalysisResult.mainOwnDirectUses reading.original.completed.returned]
  have block := (ReportSites.Target.full_transfer (x := x)
    reading.original.main.original.source ScalarReadEffects.emptyRoutineSet_length).2
  cases x with
  | routine id =>
    rcases site with declaration | statement
    · exact ReportSites.Target.callee_left (reading.declarations declaration) _
    · exact ReportSites.Target.callee_right _ (block (.inr statement)).callee
  | runtime op =>
    simp only [ReportSites.Target.InFields, PackageMain.acceptedResult, Names.OperationSet.get_union]
    rw [Bool.or_eq_true]
    rcases site with declaration | statement
    · exact .inl (reading.declarations declaration)
    · exact .inr (block (.inr statement)).runtime

private theorem prefix_view (reading : Reading ctx sources) :
    Locking.CatalogPrefix reading.program.body.info reading.metadata := by
  obtain ⟨_, _, owner, scope, routines, _⟩ := reading.metadata_source
  refine ⟨owner, scope, ?_, ?_⟩
  · rw [routines, completeMetadata_count reading.program.complete]
    exact Nat.le_refl _
  · intro id _ _
    rw [Metadata.routineAt, Metadata.routineAt, routines]

theorem routine_recorded (reading : Reading ctx sources) {x owner}
    (site : reading.site x (.routine owner)) :
    reading.metadata.protectedRoutineCount < owner ∧ owner ≤ reading.metadata.routines.length ∧
      x.RowResult (reading.metadata.routineAt owner) := by
  obtain ⟨row, member, rfl, source⟩ := site
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let base := PackageReaders.unitCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  have view := Locking.catalog_prefixes (base := base)
    (expression := MainPhysical.expression file) (calls := calls)
    reading.program.sourceSuffix.completions reading.prefix_view row member
  have outside := reading.original.inventory.routineSource.outside row member
  obtain ⟨parsed, room, advanced⟩ := reading.program.sourceSuffix.completions.readings row member
  change Completion.run (MainPhysical.expression file) calls file.prefixBytes
    row.before.globals row.before.info = row.result at parsed
  have accepted : (Completion.run (MainPhysical.expression file) calls file.prefixBytes
      row.before.globals row.before.info).globals.position ≠ 0 := by
    rw [parsed]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
  have ordinal := (Completion.accepted_tables accepted).1
  rw [parsed] at ordinal
  obtain ⟨_, active, stored⟩ := reading.installed_ordinary_row member
  refine ⟨?_, ordinal ▸ active, ?_⟩
  · rw [view.scope]
    exact Nat.lt_of_not_ge (of_decide_eq_false outside)
  · rw [← ordinal, stored]
    exact ReportSites.Target.inventory_row reading.original.inventory.routineSource row member room source

theorem direct_of_site (reading : Reading ctx sources) {caller id}
    (site : reading.site (.routine id) caller) : Locking.Direct reading.metadata caller id := by
  cases caller with
  | main => exact reading.main_recorded site
  | routine owner =>
    obtain ⟨outside, active, row⟩ := reading.routine_recorded site
    exact ⟨Nat.zero_lt_of_lt outside, active, row⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
