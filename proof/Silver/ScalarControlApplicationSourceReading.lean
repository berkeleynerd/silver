module

public import Silver.ScalarControlApplicationSourceTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose ApplicationPackages ApplicationPackageBodies ControlBlocks
open Ordinary (OriginalBody Scope)

/-- The original composition, lexical scope and mask traversal all concern
this particular decoded block. -/
structure SourceBlock {file} (p : OriginalBody file) (scope : Scope) (flag : Bool)
    (before after : ApplicationScan) (code : Block) : Prop where
  source : Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
    (p.sources.lengths [] scope.ctx) before code after
  traits : p.Traits scope flag code
  masks : MaskTrace file scope.ctx scope.catalog (p.sources.bodies scope.catalog)
    (p.sources.lengths []) (Application.masks before) code (Application.masks after)

theorem SourceBlock.empty {file} (p : OriginalBody file) (scope : Scope) (flag : Bool) (before : ApplicationScan) :
    SourceBlock p scope flag before before .empty := ⟨.empty, p.empty_traits .., .empty⟩

theorem SourceBlock.append {file p scope flag before middle after head rest}
    (one : SourceBlock (file := file) p scope flag before middle head) (two : SourceBlock p scope flag middle after rest) :
    SourceBlock p scope flag before after (head.append rest) :=
  ⟨one.source.append two.source, p.append_traits one.traits two.traits, one.masks.append two.masks⟩

/-- Both a procedure and an ordinary basic statement use the native dispatch
and the original invocation's reader tables at the inspected cursor. -/
theorem source_leaf {file} {p : OriginalBody file} {scope before}
    (entry : p.Entry scope before) (positive : (p.site scope before).read.scan.position ≠ 0) :
    let site := p.site scope before
    ∃ code, site.block = some code ∧ SourceBlock p scope before.allowProcedureCalls before site.read code := by
  let site := p.site scope before
  obtain ⟨_, context⟩ := entry.basicSource positive
  have model : site.ctx.model = scope.ctx := entry.model
  have ready : site.text.Ready := by
    change (TextAssignment.Site.mk site.ctx.model before scope.catalog (p.sources.bodies scope.catalog)
      (p.sources.lengths [] site.ctx.model) : TextAssignment.Site file).Ready
    rw [model]
    exact ⟨entry.ready, entry.compatible, entry.path, entry.started, entry.bounded⟩
  have flow : site.sources.model [] site.ctx.model = site.ctx.model.flow := model ▸ entry.scalarFlow
  have arrays : site.ctx.model.ArraysReady file.prefixBytes := model ▸ entry.arrays
  rcases BasicStatement.source_block site ready flow arrays positive with ⟨item, src, found⟩ | ⟨id, payload, src, found⟩
  · refine ⟨.basic item .empty, found, ?_⟩
    change Statements.StepAt file site.ctx.model scope.catalog (p.sources.bodies scope.catalog)
        (p.sources.lengths [] site.ctx.model) before item site.read at src
    rw [model] at src
    exact ⟨.basic src .empty, ⟨trivial, trivial, fun _ => trivial, trivial⟩, .basic src entry.readers .empty⟩
  · refine ⟨.procedure (ProcedureCall.originalStatement site.procedure payload id) .empty, found, ?_⟩
    have call := ProcedureCall.At.native src context entry.caller rfl
    have chosen := selected_source src
    have trace : MaskTrace file site.ctx.model site.catalog (p.sources.bodies site.catalog)
          (p.sources.lengths []) (masks before) (.procedure _ .empty) (masks site.read) :=
        .procedure src context .empty
    change ProcedureCall.At file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) p.layout before
        (ProcedureCall.originalStatement site.procedure payload id) site.read at call
    change (ProcedureTables.mk scope.procedures scope.catalog.library site.ctx.model.arrayTypes scope.catalog.role).selected
        (ProcedureCall.originalStatement site.procedure payload id) at chosen
    rw [model] at call chosen trace
    exact ⟨.procedure call .empty, ⟨trivial, trivial, fun disabled => (src.impossible disabled).elim, chosen, trivial⟩, trace⟩

theorem source_basic {file} {p : OriginalBody file} {scope before}
    (entry : p.Entry scope before) (selected : select scope before = .basic)
    (accepted : (basic p scope before).scan.position ≠ 0) :
    ∃ code, SourceTree.Trace (sourceStep p) (.statement scope before) code ∧
      SourceBlock p scope before.allowProcedureCalls before (basic p scope before) code := by
  let site := p.site scope before
  have positive : site.read.scan.position ≠ 0 := accepted
  obtain ⟨code, found, source⟩ := source_leaf entry positive
  have flag : site.read.allowProcedureCalls = before.allowProcedureCalls := (entry.basicSource positive).1.fields.1
  have raw : basic p scope before = site.read := by
    change {site.read with allowProcedureCalls := before.allowProcedureCalls} = site.read
    rw [← flag]
  refine ⟨code, SourceTree.Trace.leaf ?_, raw.symm ▸ source⟩
  change sourceStatement p scope before = _
  rw [sourceStatement, selected, found]; rfl

theorem source_choice {file p scope state item guard rest} (frame : GuardFrames (file := file) p scope state item guard)
    {yesCode noCode} (yes : SourceBlock p scope state.value.allowProcedureCalls (positiveScan p scope state) item.branch yesCode)
    {start finish : ApplicationScan} (negative : start.scan.facts = item.whenFalse) (otherMasks : armEffects start = armEffects item.branch)
    (no : SourceBlock p scope state.value.allowProcedureCalls start finish noCode) (last : finish.scan.facts = rest)
    {before after : ApplicationScan} (begins : state.value.scan.facts = before.scan.facts)
    (ends : after.scan.facts = item.branch.scan.facts.join rest)
    (initial : armEffects before = armEffects state.value) (final : armEffects after = armEffects finish) :
    SourceBlock p scope state.value.allowProcedureCalls before after (.conditional guard yesCode noCode .empty) := by
  have yesSource := yes.source
  rw [← frame.positive] at yesSource
  have hazard : guard.thenInput.scan.outputOnInvalid = state.value.scan.outputOnInvalid := by
    rw [frame.source.input]
    rfl
  refine ⟨.conditional frame.source begins yesSource no.source (negative.trans frame.negative) ?_
      (.ofBranches hazard (congrArg Prod.snd initial).symm (congrArg Prod.snd otherMasks)
        (congrArg Prod.snd final)) .empty,
    p.choice_traits guard yes.traits no.traits, ?_⟩
  · rw [ends, ← last, ParseContext.flow_join]
  · have guarded : masks (positiveScan p scope state) = (masks before).guard scope.ctx scope.catalog guard := by
      calc
        _ = masks (Control.thenInput file.prefixBytes scope.ctx scope.catalog state.value guard.condition) :=
          congrArg masks (frame.positive.symm.trans frame.source.input)
        _ = (masks state.value).guard scope.ctx scope.catalog guard := by simp only [masks, Masks.guard, Control.thenInput, ApplicationScan.withReadEffect, ApplicationScan.readEffect, ScalarReadEffects.unionReads]
        _ = _ := congrArg (fun m : Masks => m.guard scope.ctx scope.catalog guard) (congrArg Prod.fst initial).symm
    have positive := yes.masks
    have alternative := no.masks
    rw [guarded] at positive
    rw [show masks start = masks item.branch from congrArg Prod.fst otherMasks] at alternative
    rw [show masks after = masks finish from congrArg Prod.fst final]
    exact .conditional ⟨_, _, frame.parsed⟩ positive alternative .empty

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
