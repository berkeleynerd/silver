module

public import Silver.ProtectedEdgeSites
public import Silver.ProtectedControlCompositionFrames
public import Silver.ProtectedControlMaskTrace
public import Silver.ScalarControlApplicationFullBasicFlow

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed ProcedureCallNative

theorem ProcedureReading.impossible {file site layout id after trace}
    (_read : ProcedureReading (file := file) site layout id after trace)
    (disabled : site.before.allowProcedureCalls = false ∨
      (site.catalog.role = .closedLocal ∧ site.locals.items = [])) : False := by
  rcases disabled with flag | ⟨role, empty⟩
  · exact Bool.noConfusion (flag.symm.trans trace.enabled)
  · have signature := original_signature trace.header
    have head := (resolve_post trace.originBound ((resolve_iff trace.originBound).mpr trace.header)).2.2
    cases id with
    | localProcedure i =>
      have active : i ≤ site.locals.items.length := signature.2.1
      have positive : 0 < i := signature.1
      rw [empty] at active
      exact (Nat.not_lt_of_ge active) positive
    | libraryProcedure i =>
      change validHead site.catalog site.locals (some (.libraryProcedure i, after)) = true at head
      simp [validHead, role] at head

end Silver.Packages.ProtectedObjects.ApplicationBasic

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ControlBlocks
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)
open ProtectedObjects

/-- Every accepted branch of the complete original basic wrapper supplies
the actual decoded block and its universal semantic composition. Getter and
acquiring-procedure cases retain their own source certificates. -/
theorem full_basic_composition {file p scope before}
    (entry : OriginalBody.Entry (file := file) p scope before) (valid : file.Valid)
    (completed : scope.catalog.library.completed ≤ scope.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes)
      (p.sources.bodies scope.catalog))
    (accepted : (ApplicationBasic.read (p.site scope before)).scan.position ≠ 0) :
    ∃ code, ApplicationBasic.block (p.site scope before) = some code ∧
      Full.Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
        (p.sources.lengths [] scope.ctx) before code (ApplicationBasic.read (p.site scope before)) ∧
      p.Traits scope before.allowProcedureCalls code ∧
      FullMaskTrace file scope.ctx scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [])
        (masks before) code (masks (ApplicationBasic.read (p.site scope before))) ∧
      Locking.Sites file p.sources scope.catalog before.acquiresProtected code
        (ApplicationBasic.read (p.site scope before)).acquiresProtected := by
  let site := p.site scope before
  have context := entry.procedureContext
  have model : site.ctx.model = scope.ctx := entry.model
  have declared : SameDeclarations (CatalogDeclarations.lookup site.catalog site.ctx.model.arrayTypes)
      (site.sources.bodies site.catalog) := by
    change SameDeclarations (CatalogDeclarations.lookup scope.catalog site.ctx.model.arrayTypes)
      (p.sources.bodies scope.catalog)
    rw [model]
    exact declarations
  have original := ApplicationBasic.original site entry.bounded accepted
  change ∃ code, ApplicationBasic.block site = some code ∧
    Full.Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
      (p.sources.lengths [] scope.ctx) before code (ApplicationBasic.read site) ∧
    p.Traits scope before.allowProcedureCalls code ∧
    FullMaskTrace file scope.ctx scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [])
      (masks before) code (masks (ApplicationBasic.read site)) ∧
    Locking.Sites file p.sources scope.catalog before.acquiresProtected code (ApplicationBasic.read site).acquiresProtected
  generalize ApplicationBasic.read site = out at original accepted ⊢
  cases original with
  | fallback fallthrough =>
    have live : site.read.scan.position ≠ 0 := accepted
    obtain ⟨code, decoded, source⟩ := source_leaf entry live
    have basic := (entry.basicSource live).1
    refine ⟨code, (ApplicationBasic.block_fallback fallthrough).trans decoded, ?_, source.traits, FullMaskTrace.ofOrdinary source.masks, ?_⟩
    · rw [ApplicationBasic.original_body_copy basic]
      exact Full.Composition.ofOrdinary source.source
    · have ready : site.text.Ready := by
        change (TextAssignment.Site.mk site.ctx.model before scope.catalog (p.sources.bodies scope.catalog)
          (p.sources.lengths [] site.ctx.model) : TextAssignment.Site file).Ready
        rw [model]
        exact ⟨entry.ready, entry.compatible, entry.path, entry.started, entry.bounded⟩
      exact Locking.Sites.fallback site fallthrough ready context.flow context.arrays live decoded
  | getter enabled assignment target call source value allowed progress bodyValid =>
    let reading : ApplicationBasic.GetterReading site call :=
      ⟨context, valid, entry.started, entry.bounded, enabled, assignment, target, completed,
        declared, source, value, allowed, progress, bodyValid⟩
    let code := Block.basic (ApplicationBasic.getterStatement site call) .empty
    have composed : Full.Composition file site.ctx.model site.catalog (site.sources.bodies site.catalog) p.layout
        (p.sources.lengths [] site.ctx.model) site.before code (ApplicationBasic.getterResult site) :=
      .getter reading rfl rfl .empty
    have traced : FullMaskTrace file site.ctx.model site.catalog (site.sources.bodies site.catalog) (site.sources.lengths [])
        (masks site.before) code (masks (ApplicationBasic.getterResult site)) := .getter reading .empty
    change Full.Composition file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) p.layout
      (p.sources.lengths [] site.ctx.model) before code (ApplicationBasic.getterResult site) at composed
    change FullMaskTrace file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [])
      (masks before) code (masks (ApplicationBasic.getterResult site)) at traced
    rw [model] at composed traced
    obtain ⟨id, selected, _⟩ := source.header.selected
    exact ⟨code, reading.block, composed, ⟨trivial, trivial, fun _ => trivial, trivial⟩,
      traced, _, .getter rfl reading selected⟩
  | procedure enabled assignment permission id after head acquired start parsed entries checked source progress =>
    let trace := ApplicationBasic.procedure_trace site permission head entry.started entry.bounded source progress
    let reading : ApplicationBasic.ProcedureReading site p.layout id after trace :=
      ⟨context, entry.caller, enabled, assignment, acquired⟩
    let code := Block.procedure (ApplicationBasic.procedureStatement site id after trace) .empty
    have composed : Full.Composition file site.ctx.model site.catalog (site.sources.bodies site.catalog) p.layout
        (p.sources.lengths [] site.ctx.model) site.before code (ApplicationBasic.procedureResult site id after) :=
      .acquiring reading rfl rfl ⟨fun _ => rfl, fun _ => rfl⟩ .empty
    have traced : FullMaskTrace file site.ctx.model site.catalog (site.sources.bodies site.catalog) (site.sources.lengths [])
        (masks site.before) code (masks (ApplicationBasic.procedureResult site id after)) := .acquiring reading .empty
    have chosen := reading.selected
    change Full.Composition file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) p.layout
      (p.sources.lengths [] site.ctx.model) before code (ApplicationBasic.procedureResult site id after) at composed
    change (ProcedureTables.mk scope.procedures scope.catalog.library site.ctx.model.arrayTypes scope.catalog.role).selected
      (ApplicationBasic.procedureStatement site id after trace) at chosen
    change FullMaskTrace file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [])
      (masks before) code (masks (ApplicationBasic.procedureResult site id after)) at traced
    rw [model] at composed chosen traced
    exact ⟨code, reading.block, composed, ⟨trivial, trivial,
      fun disabled => (reading.impossible disabled).elim, chosen, trivial⟩, traced, _, .acquiring rfl reading⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
