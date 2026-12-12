module

public import Silver.ScalarProcedureCallNativeEffects
public import Silver.ApplicationPackageHiddenProcedure
public import Silver.ProtectedOrdinaryVisibleState
public import Silver.ApplicationPackageMainVisibleState
public import Silver.ScalarInitializerEntries

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings Packages ApplicationPackages
open ApplicationPackageFrameLayout ApplicationPackageEffects ApplicationPackageObjectRows

private theorem WritableAt.other {s : Site} {f row slot} (source : WritableAt s f row)
    (original : OriginalRow s.ctx (.integer slot)) (hidden : ¬OriginalLookup s.text.bytes s.ctx (.integer slot)) :
    ScalarProcedures.targetCell (procedureTargetIdentity s.ctx row.target) ≠ .integer slot := by
  have positive := source.target ▸ source.accepted
  have named := procedureTargetActual_name positive
  change WritableNameAt s.text.bytes s.ctx row.first (s.target row.first f).after
    (ScalarProcedures.targetCell (procedureTargetIdentity s.ctx (s.target row.first f))) at named
  rw [← source.target] at named
  intro same
  rw [same] at named
  exact hidden (writable_integer_original original named)

theorem ArgumentsAt.hidden {file bodies c rows order inputs outputs slot}
    (args : ArgumentsAt file bodies c rows order inputs outputs)
    (original : OriginalRow c.site.ctx (.integer slot))
    (hidden : ¬OriginalLookup c.site.text.bytes c.site.ctx (.integer slot)) :
    ∀ target ∈ outputs, ScalarProcedures.targetCell target ≠ .integer slot := by
  induction args with
  | nil => simp
  | @cons i order arg target inputs outputs item tail ih =>
    cases item with
    | expression => exact ih
    | output _ object _ | inputOutput _ object _ =>
      intro t member
      rcases List.mem_cons.mp member with rfl | later
      · exact object.other original hidden
      · exact ih _ later

theorem CallAt.local_flow {file bodies c read start parsed entries checked result id} {p : ProcedureCall.Payload}
    (source : CallAt c read start parsed entries checked result) (localId : c.id = .localProcedure id)
    (args : ArgumentsAt file bodies c parsed.rows c.slots p.inputs p.outputs)
    (signature : p.signature = semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes)
    (effects : p.effects = c.item.effects)
    (count : c.site.before.scan.count = c.site.ctx.scalarNames.length) :
    c.site.ctx.flow result.scan.facts = p.afterCall (p.afterLocal (c.site.ctx.flow c.site.before.scan.facts)) := by
  have actual := source.explicit_flow args signature count
  rw [source.finished]
  have transferred := congrArg c.afterFlow actual.2
  simpa only [Invocation.finish, localId, Invocation.applyEffects_flow, Invocation.afterFlow, ProcedureCall.Payload.afterCall,
    ProcedureCall.Payload.summary, effects] using transferred

private theorem CallAt.library_flow {file} {s : Sources file} {c read start parsed entries checked result id}
    {p : ProcedureCall.Payload} (source : CallAt c read start parsed entries checked result)
    (libraryId : c.id = .libraryProcedure id) (frame : Context s c.site)
    (args : ArgumentsAt file (s.bodies c.site.catalog) c parsed.rows c.slots p.inputs p.outputs)
    (signature : p.signature = semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes)
    (effects : p.effects = c.item.effects) :
    c.site.ctx.flow result.scan.facts = p.afterCall (ApplicationPackageCalls.resetSlotsFlow c.site.ctx.scalarNames
      (c.resetSlots parsed) (p.afterLocal (c.site.ctx.flow c.site.before.scan.facts))) := by
  have actual := source.explicit_flow args signature frame.count
  rw [source.finished, library_reset libraryId frame.body frame.base.size actual.1, actual.2]
  simp only [Invocation.afterFlow, ProcedureCall.Payload.afterCall, ProcedureCall.Payload.summary, effects]

/-- Main's own unqualified names follow the package declarations. Therefore
the physical pass resets no Main slot, even if a local has a package state's
spelling. The callee still writes its package frame at runtime. -/
theorem CallAt.main_flow {file} {s : Sources file} {c read start parsed entries checked result id first}
    {p : ProcedureCall.Payload} (source : CallAt c read start parsed entries checked result)
    (libraryId : c.id = .libraryProcedure id) (frame : Context s c.site)
    (args : ArgumentsAt file (s.bodies c.site.catalog) c parsed.rows c.slots p.inputs p.outputs)
    (signature : p.signature = semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes)
    (effects : p.effects = c.item.effects)
    (own : ApplicationPackageMain.ScalarsFrom first c.site.ctx.scalarNames)
    (earlier : ∀ state ∈ c.site.catalog.library.states, state.name.first < first) :
    c.site.ctx.flow result.scan.facts = p.afterCall (p.afterPackage c.site.ctx Initializers.localLayout
      ((c.site.catalog.library.routineAt id).effects c.site.catalog.library).writes
      (c.site.ctx.flow c.site.before.scan.facts)) := by
  have raw := source.library_flow libraryId frame args signature effects
  have empty := ApplicationPackageMain.main_reset_slots_empty (text := c.site.text.bytes) parsed.writes own earlier
  change c.resetSlots parsed = [] at empty
  rw [empty] at raw
  exact raw

/-- Package calls reset their actual hidden and explicit write cells. If a
lexical binder shadows a private scalar, its declaration range is preserved
through all explicit output updates and the omitted native reset. -/
theorem CallAt.package_flow {file} {s : Sources file} {c read start parsed entries checked result id}
    {p : ProcedureCall.Payload} (source : CallAt c read start parsed entries checked result)
    (libraryId : c.id = .libraryProcedure id) (role : c.site.catalog.role = .packageRoutine)
    (frame : Context s c.site)
    (args : ArgumentsAt file (s.bodies c.site.catalog) c parsed.rows c.slots p.inputs p.outputs)
    (signature : p.signature = semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes)
    (effects : p.effects = c.item.effects)
    (bound : Nat) (declarations : OrdinaryState.StateNames c.site.text.bytes c.site.catalog.library.states)
    (fields : ScalarStateFields c.site.catalog.library.states c.site.ctx.scalarNames)
    (hiddenRanges : ∀ slot identity, (layout bound c.site.catalog.library c.site.ctx).integers slot = .global identity →
      ¬OriginalLookup c.site.text.bytes c.site.ctx (.integer slot) →
      (c.site.ctx.flow c.site.before.scan.facts).scalars slot = c.site.ctx.analysis.declared slot) :
    c.site.ctx.flow result.scan.facts = p.afterCall (p.afterPackage c.site.ctx (layout bound c.site.catalog.library c.site.ctx)
      ((c.site.catalog.library.routineAt id).effects c.site.catalog.library).writes
      (c.site.ctx.flow c.site.before.scan.facts)) := by
  let flow := c.site.ctx.flow c.site.before.scan.facts
  have hiddenAfter (slot identity : Nat) (global : (layout bound c.site.catalog.library c.site.ctx).integers slot = .global identity)
      (hidden : ¬OriginalLookup c.site.text.bytes c.site.ctx (.integer slot)) :
      (p.afterLocal flow).scalars slot = c.site.ctx.analysis.declared slot :=
    (ScalarProcedures.afterTargets_other_integer
      (args.hidden (OrdinaryState.global_integer_original declarations global) hidden) p.outputTypes flow).trans
      (hiddenRanges slot identity global hidden)
  have reset := OrdinaryState.resetSlotsFlow_source_hidden (writes := parsed.writes) bound declarations frame.base.size
    frame.base.body fields (p.afterLocal flow) hiddenAfter
  have cells := source.write_cells frame.library (Or.inr role) args bound
  have physical := resetGlobalFlow_membership (declared := c.site.ctx.analysis.declared)
    (layout := layout bound c.site.catalog.library c.site.ctx) cells (p.afterLocal flow)
  rw [libraryId] at physical
  exact (source.library_flow libraryId frame args signature effects).trans (congrArg p.afterCall (reset.trans physical))

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
