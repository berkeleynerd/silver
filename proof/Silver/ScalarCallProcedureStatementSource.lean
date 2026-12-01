module

public import Silver.ScalarCallProcedureStatement

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Predicate Packages ExpressionFunctions ProcedureCallNative ApplicationPackages

theorem Original.statement_facts {file} {s : Sources file} {site id payload after}
    (original : Original s site id payload after) (context : Context s site)
    {layout} (frame : CallerFrame site layout) :
    OriginalArguments file (callerAt site.ctx) payload.inputs ∧
      payload.check (callerAt site.ctx) (s.bodies site.catalog) (site.ctx.flow site.before.scan.facts) =
        some (payload.obligations (callerAt site.ctx) (s.bodies site.catalog) (site.ctx.flow site.before.scan.facts)) ∧
      site.ctx.flow after.scan.facts = ProcedureCallNative.outFlow site layout payload id := by
  cases original with
  | statement trace =>
    obtain ⟨_, arguments, checked⟩ := checked_payload _ context trace.headStart trace.headBound trace.call
    exact ⟨arguments, checked, trace.flow context frame⟩

/-- The containing body supplies its actual caller layout. The constructor
retains the native trace, its original readers, and the source-derived layout;
it does not assume any call executes successfully. -/
inductive At (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (layout : FrameLayout) (before : ApplicationScan) :
    Statement → ApplicationScan → Prop
  | native {s : Sources file} {locals id payload after}
      (original : Original s ⟨file.text, ctx, catalog, locals, before⟩ id payload after)
      (context : Context s ⟨file.text, ctx, catalog, locals, before⟩)
      (frame : CallerFrame ⟨file.text, ctx, catalog, locals, before⟩ layout)
      (same : s.bodies catalog = static) :
      At file ctx catalog static layout before
        (originalStatement ⟨file.text, ctx, catalog, locals, before⟩ payload id) after

theorem At.facts {file ctx catalog static layout before call after}
    (source : At file ctx catalog static layout before call after) :
    OriginalArguments file (callerAt ctx) call.payload.inputs ∧
      call.payload.check (callerAt ctx) static (ctx.flow before.scan.facts) =
        some (call.payload.obligations (callerAt ctx) static (ctx.flow before.scan.facts)) ∧
      discharged (call.payload.obligations (callerAt ctx) static (ctx.flow before.scan.facts)) = true ∧
      ctx.flow after.scan.facts = call.after ctx layout (ctx.flow before.scan.facts) := by
  cases source with
  | native original context frame same =>
    obtain ⟨arguments, checked, flow⟩ := original.statement_facts context frame
    rw [originalStatement_payload, originalStatement_flow]
    rw [same] at checked
    exact ⟨arguments, checked, Payload.discharged checked, flow⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
