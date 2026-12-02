module

public import Silver.ScalarControlApplicationFootprint
public import Silver.ScalarControlApplicationRebinding
public import Silver.ScalarInitializerClosedStatementEntry
public import Silver.ScalarExpressionFunctionPackageNativeTables
public import Silver.ApplicationPackageObjectLayout

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageEffects ApplicationPackageFrameLayout
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody)

def context (s : InitializationFrame) : ParseContext := procedurePrefixContext s.frame 0

def scope (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) : Ordinary.Scope :=
  ⟨file.prefixBytes, context s, h.catalog, {}⟩

def input (h : PackageHeader) (s : InitializationFrame) : ApplicationScan :=
  {scan := bodyOf ⟨s.frame, s.initialized, false⟩, allowProcedureCalls := decide (h.item.kind = .procedure), reads := s.reads}

noncomputable def machine (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (tables : Visibility.Catalog → Bodies) : OriginalBody file :=
  {(ClosedPhysical.machine file ctx tables) with layout := layout file.prefixBytes.length catalog.library ctx}

/-- The original Application_Tail callback used inside Package_Completion_At.
All seven operands are supplied by its caller, including both catalogues. -/
noncomputable def tail (invocation : OriginalFile) (text : Source) (ctx : ParseContext) (before : ApplicationScan)
    (stop : BodyStop) (required : Bool) (catalog : Visibility.Catalog) (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let p := machine file ctx catalog (fun c => CatalogDeclarations.lookup c ctx.arrayTypes)
  Application.body p ⟨text, ctx, catalog, procedures⟩ before stop required

/-- The earlier state and the context after installing output formals come
from the declaration and initialization traversals. -/
structure Frame (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) : Prop where
  valid : Expressions.ValidState file.prefixBytes s.frame
  scalars : ScalarMetadata.HeaderReady s.frame.scalarNames
  closed : ApplicationPackageRoutineClosedFrames.Closed s.frame
  first : file.first ≤ s.frame.position
  fields : ScalarStateFields h.signature.info.states s.frame.scalarNames
  earlier : ∀ state ∈ h.signature.info.states, state.name.first < s.frame.position
  declarations : StateDeclarations file.prefixBytes h.signature.info.states
  typed : h.signature.info.Typed
  bounds : ∀ state ∈ h.signature.info.states, state.declaredBounds.isEmpty = false

theorem Frame.closed_context {file h s} (frame : Frame file h s) : ClosedFunctionContext (context s) := by
  apply ClosedFunctionContext.ofEmpty frame.closed.pure _ frame.closed.names frame.closed.arrayNames
  change decide (s.frame.dynamicFirst ≠ 0) = false
  simp only [frame.closed.dynamicFirst, ne_eq, not_true_eq_false, decide_false]

private theorem length_sources (text : Source) (ctx : ParseContext) :
    Application.LengthSources text ctx (initializerLengths text ctx) := by
  intro slot _ _
  apply Application.length_compare_targets
  intro facts pos r parsed
  cases parsed with
  | comparison => exact ⟨_, _, _, rfl⟩

theorem Frame.family {file h s} (frame : Frame file h s) (tables : Visibility.Catalog → Bodies) :
    Application.Family (machine file (context s) h.catalog tables) (scope file h s) := by
  refine ⟨(by intro impossible; cases impossible), fun _ => frame.bounds, fun _ => rfl, ?_, ?_⟩
  · intro names
    apply MainPhysical.ordinaryLengths
    change ∀ name ∈ s.frame.names, name.staticLength ≤ maxSourceLength
    rw [frame.closed.names]
    intro name absent
    cases absent
  · intro _ _
    apply length_sources

theorem Frame.entry {file h s} (frame : Frame file h s) (valid : file.Valid) (tables : Visibility.Catalog → Bodies) :
    (machine file (context s) h.catalog tables).Entry (scope file h s) (input h s) := by
  let c := context s
  let source : ClosedPhysical.StatementFrame file s.frame 0 :=
    ⟨frame.valid, frame.scalars, Nat.zero_le _, frame.closed.names, frame.closed.dynamicFirst, frame.first⟩
  have model : ((machine file c h.catalog tables).native (scope file h s)).model = c :=
    congrArg (fun ctx : ParseContext => {ctx with scalarNames := c.scalarNames}) (ClosedPhysical.nativeContext_model c frame.closed_context.noArguments)
  refine ⟨rfl, model, rfl, source.context valid _, rfl, frame.valid.arrays.1, frame.first, frame.valid.1,
    ScalarMetadata.initial_compatible .., ?_, frame.valid.booleans.1, ProcedureBindings.valid_empty _, frame.typed, ?_⟩
  · change (initialFacts c.hasArguments).Bounded
    rw [frame.closed_context.noArguments]
    exact Nat.zero_le _
  · change ProcedureCallNative.CallerFrame
      ⟨file.text, ((machine file c h.catalog tables).native (scope file h s)).model, h.catalog, {}, input h s⟩
      (layout file.prefixBytes.length h.signature.info c)
    rw [model]
    apply ProcedureCallNative.CallerFrame.packageBody file.prefixBytes.length rfl frame.declarations frame.fields.bodyEnvironment
    intro slot _ _ _
    change (ExpressionFunctions.initialFlow c).scalars slot = c.analysis.declared slot
    rw [ExpressionFunctions.initialFlow_declared c frame.closed_context.noArguments rfl]

theorem Frame.prior {file h s} (frame : Frame file h s) : Application.PriorStates (scope file h s) (input h s) :=
  fun _ => frame.earlier

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
