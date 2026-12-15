module

public import Silver.ScalarControlPackageContext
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

def scope (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) : Ordinary.Scope :=
  ⟨file.prefixBytes, bodyContext h s, h.catalog, {}⟩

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
  declarations : OrdinaryState.StateNames file.prefixBytes h.signature.info.states
  typed : h.signature.info.Typed
  bounds : ∀ state ∈ h.signature.info.states, state.declaredBounds.isEmpty = false

theorem Frame.closed_context {file h s} (frame : Frame file h s) : ClosedFunctionContext (context s) := by
  apply ClosedFunctionContext.ofEmpty frame.closed.pure _ frame.closed.names frame.closed.arrayNames
  change decide (s.frame.dynamicFirst ≠ 0) = false
  simp only [frame.closed.dynamicFirst, ne_eq, not_true_eq_false, decide_false]

theorem Frame.closed_body_context {file h s} (frame : Frame file h s) : ClosedFunctionContext (bodyContext h s) :=
  ⟨frame.closed_context.pure, frame.closed_context.noArguments, frame.closed_context.noNames,
    frame.closed_context.arrayViews⟩

theorem Frame.statementFrame {file h s} (frame : Frame file h s) : ClosedPhysical.StatementFrame file s.frame 0 :=
  ⟨frame.valid, frame.scalars, Nat.zero_le _, frame.closed.names, frame.closed.dynamicFirst, frame.first⟩

private theorem length_sources (text : Source) (ctx : ParseContext) :
    Application.LengthSources text ctx (initializerLengths text ctx) := by
  intro slot _ _
  apply Application.length_compare_targets
  intro facts pos r parsed
  cases parsed with
  | comparison => exact ⟨_, _, _, rfl⟩

theorem Frame.family {file h s} (frame : Frame file h s) (tables : Visibility.Catalog → Bodies) :
    Application.Family (machine file (bodyContext h s) h.catalog tables) (scope file h s) := by
  refine ⟨(by intro impossible; cases held : h.inAction <;> simp [scope, PackageHeader.catalog, held] at impossible),
    fun _ => frame.bounds, fun _ => rfl, ?_, ?_⟩
  · intro names
    apply MainPhysical.ordinaryLengths
    change ∀ name ∈ s.frame.names, name.staticLength ≤ maxSourceLength
    rw [frame.closed.names]
    intro name absent
    cases absent
  · intro _ _
    apply length_sources

theorem Frame.entry {file h s} (frame : Frame file h s) (valid : file.Valid) (tables : Visibility.Catalog → Bodies) :
    (machine file (bodyContext h s) h.catalog tables).Entry (scope file h s) (input h s) := by
  let c := bodyContext h s
  have model : ((machine file c h.catalog tables).native (scope file h s)).model = c :=
    congrArg (fun ctx : ParseContext => {ctx with scalarNames := c.scalarNames}) (ClosedPhysical.nativeContext_model c frame.closed_body_context.noArguments)
  refine ⟨rfl, model, rfl, frame.statementFrame.context valid _ (decide (h.item.kind = .procedure)), rfl, frame.valid.arrays.1, frame.first, frame.valid.1,
    ScalarMetadata.initial_compatible .., ?_, frame.valid.booleans.1, ProcedureBindings.valid_empty _, frame.typed, ?_⟩
  · exact Adapter.initialFacts_bounded _
  · change ProcedureCallNative.CallerFrame
      ⟨file.text, ((machine file c h.catalog tables).native (scope file h s)).model, h.catalog, {}, input h s⟩
      (layout file.prefixBytes.length h.signature.info c)
    rw [model]
    have hidden : Application.Hidden file.prefixBytes c (layout file.prefixBytes.length h.signature.info c)
        (c.flow (input h s).scan.facts) := by
      intro slot _ _ _
      have declared := congrFun (congrArg Flow.scalars
        (ExpressionFunctions.initialFlow_declared (context s) frame.closed_context.noArguments rfl)) slot
      cases kind : h.item.kind with
      | function => rw [bodyFlow_function s kind]; exact declared
      | procedure => rw [bodyFlow_procedure s kind]; exact declared
    cases held : h.inAction with
    | false =>
      exact .packageBody file.prefixBytes.length (by simp [PackageHeader.catalog, held])
        frame.declarations frame.fields.bodyEnvironment hidden
    | true =>
      exact .protectedAction file.prefixBytes.length (by simp [PackageHeader.catalog, held])
        frame.declarations frame.fields.bodyEnvironment hidden

theorem Frame.prior {file h s} (frame : Frame file h s) : Application.PriorStates (scope file h s) (input h s) :=
  fun _ => frame.earlier

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
