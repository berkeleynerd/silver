module

public import Silver.ScalarCallProcedureStatement
public import Silver.PackageGlobalChecking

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

/-- The call keeps the original scan, readers and physical caller frame.
Lexical loop copies can change local addresses. Every captured global and
every output reset must keep its identity in the enclosing layout. -/
inductive At (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (layout : FrameLayout) (before : ApplicationScan) :
    Statement → ApplicationScan → Prop
  | original {s : Sources file} {locals id payload after physical}
      (original : Original s ⟨file.text, ctx, catalog, locals, before⟩ id payload after)
      (context : Context s ⟨file.text, ctx, catalog, locals, before⟩)
      (frame : CallerFrame ⟨file.text, ctx, catalog, locals, before⟩ physical)
      (same : s.bodies catalog = static) (addresses : physical.GlobalAgreement layout) :
      At file ctx catalog static layout before
        (originalStatement ⟨file.text, ctx, catalog, locals, before⟩ payload id) after

theorem At.pathBounded {file ctx catalog static layout before call after}
    (source : At file ctx catalog static layout before call after) : (ctx.flow before.scan.facts).path.Bounded := by
  cases source with
  | original _ context _ _ _ => exact context.within

theorem At.runtimeFields {file ctx catalog static layout before call after}
    (source : At file ctx catalog static layout before call after) :
    effectFields after = (effectFields before).afterCall before.scan.facts.path call.payload.effects := by
  cases source with
  | original original _ _ _ _ =>
    rw [originalStatement_payload]
    exact original.runtimeFields

theorem At.outputOnInvalid {file ctx catalog static layout before call after}
    (source : At file ctx catalog static layout before call after) :
    after.scan.outputOnInvalid = (before.scan.outputOnInvalid || call.payload.summary.outputAt before.scan.facts.path) :=
  congrArg EffectFields.outputOnInvalid source.runtimeFields

theorem At.native {file ctx catalog locals before id payload after layout static} {s : Sources file}
    (original : Original s ⟨file.text, ctx, catalog, locals, before⟩ id payload after)
    (context : Context s ⟨file.text, ctx, catalog, locals, before⟩)
    (frame : CallerFrame ⟨file.text, ctx, catalog, locals, before⟩ layout)
    (same : s.bodies catalog = static) :
    At file ctx catalog static layout before (originalStatement ⟨file.text, ctx, catalog, locals, before⟩ payload id) after :=
  .original original context frame same ⟨fun _ => rfl, fun _ => rfl⟩

theorem At.relayout {file ctx catalog static physical layout before call after}
    (source : At file ctx catalog static physical before call after) (agrees : physical.GlobalAgreement layout) :
    At file ctx catalog static layout before call after := by
  cases source with
  | original original context frame same addresses =>
    exact .original original context frame same ⟨fun slot => (addresses.integers slot).trans (agrees.integers slot),
      fun slot => (addresses.booleans slot).trans (agrees.booleans slot)⟩

theorem outFlow_agrees {physical layout : FrameLayout} (agrees : physical.GlobalAgreement layout)
    (site : ProcedureCallNative.Site) (payload : Payload) (id : Identity) :
    outFlow site physical payload id = outFlow site layout payload id := by
  cases id <;> simp only [outFlow, Payload.afterPackage, Payload.allWrites, agrees.globalCells, agrees.reset]

theorem At.facts {file ctx catalog static layout before call after}
    (source : At file ctx catalog static layout before call after) :
    OriginalArguments file (callerAt ctx) call.payload.inputs ∧
      call.payload.check (callerAt ctx) static (ctx.flow before.scan.facts) =
        some (call.payload.obligations (callerAt ctx) static (ctx.flow before.scan.facts)) ∧
      discharged (call.payload.obligations (callerAt ctx) static (ctx.flow before.scan.facts)) = true ∧
      ctx.flow after.scan.facts = call.after ctx layout (ctx.flow before.scan.facts) := by
  cases source with
  | original original context frame same addresses =>
    obtain ⟨arguments, checked, flow⟩ := original.statement_facts context frame
    rw [originalStatement_payload, originalStatement_flow]
    rw [same] at checked
    exact ⟨arguments, checked, Payload.discharged checked, flow.trans (outFlow_agrees addresses ..)⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
