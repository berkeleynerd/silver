module

public import Silver.ScalarControlApplicationMaskTrace
public import Silver.ScalarControlApplicationBasicFlow

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ControlBlocks
open Ordinary (OriginalBody Scope)

private theorem traced_leaf {file} {s : BasicStatement.Site file} {after layout}
    (original : BasicStatement.Original s after) (context : ProcedureCallNative.Context s.sources s.procedure)
    (frame : ProcedureCallNative.CallerFrame s.procedure layout)
    (readers : Statements.ReaderFacts file s.ctx.model s.catalog s.text.static s.text.lengths) :
    ∃ code, Composition file s.ctx.model s.catalog s.text.static layout s.text.lengths s.before code after ∧
      code.LoopScopes s.ctx.model ∧ code.LocalBinders layout ∧
      ((s.before.allowProcedureCalls = false ∨ (s.catalog.role = .closedLocal ∧ s.locals.items = [])) → code.NoProcedures) ∧
      (ProcedureTables.mk s.locals s.catalog.library s.ctx.model.arrayTypes s.catalog.role).selectedBlock code ∧
      MaskTrace file s.ctx.model s.catalog s.text.static s.text.lengths (masks s.before) code (masks after) := by
  rcases original.leaf context frame with ⟨item, source⟩ | ⟨id, payload, source, call⟩
  · exact ⟨.basic item .empty, .basic source .empty, trivial, trivial, fun _ => trivial, trivial,
      .basic source readers .empty⟩
  · exact ⟨.procedure _ .empty, .procedure call .empty, trivial, trivial, fun disabled => (source.impossible disabled).elim,
      ⟨selected_source source, trivial⟩, .procedure source context .empty⟩

theorem basic_traced {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (accepted : (basic p scope before).scan.position ≠ 0) :
    TracedReading p scope before.allowProcedureCalls before (basic p scope before) := by
  let site := p.site scope before
  have success : site.read.scan.position ≠ 0 := accepted
  obtain ⟨original, context⟩ := entry.basicSource success
  have flag : site.read.allowProcedureCalls = before.allowProcedureCalls := original.fields.1
  have raw : basic p scope before = site.read := by
    change {site.read with allowProcedureCalls := before.allowProcedureCalls} = site.read
    rw [← flag]
  rw [raw]
  have model : site.ctx.model = scope.ctx := entry.model
  have readers : Statements.ReaderFacts file site.ctx.model site.catalog site.text.static site.text.lengths := by
    change Statements.ReaderFacts file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [] site.ctx.model)
    rw [model]
    exact entry.readers
  obtain ⟨code, source, scopes, binders, disabled, selected, trace⟩ := traced_leaf original context entry.caller readers
  change Composition file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) p.layout
    (p.sources.lengths [] site.ctx.model) before code site.read at source
  change (ProcedureTables.mk scope.procedures scope.catalog.library site.ctx.model.arrayTypes scope.catalog.role).selectedBlock code at selected
  change MaskTrace file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [] site.ctx.model)
    (masks before) code (masks site.read) at trace
  rw [model] at selected source trace
  exact ⟨code, source, ⟨model ▸ scopes, binders, disabled, selected⟩, trace⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
