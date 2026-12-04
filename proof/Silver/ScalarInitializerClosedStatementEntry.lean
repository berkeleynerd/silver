module

public import Silver.ScalarControlClosedSourceTrace
public import Silver.ScalarInitializerClosedRoutineFrames
public import Silver.ScalarInitializerMainExpression

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions ApplicationPackages

/-- The two original routine wrappers select Body_Tail or Read_Body at
the current scan and keep the procedure metadata supplied by the header. -/
noncomputable def body (invocation : OriginalFile) (required : Bool) (text : Source) (ctx : ParseContext) (scan : BodyScan)
    (stop : BodyStop) (catalog : Visibility.Catalog) (procedures : ProcedureBindings.Metadata) : BodyScan :=
  let file := CatalogOperands.fileAt invocation text
  let p := machine file ctx (fun c => CatalogDeclarations.lookup c ctx.arrayTypes)
  (p.ordinary_scan ⟨text, ctx, catalog, procedures⟩ (applicationOf scan) stop required).scan

/-- The procedure wrapper keeps the complete original scan, including read
and validity effects used when the declaration installs its summary. -/
noncomputable def procedureBodyScan (invocation : OriginalFile) (required : Bool) (text : Source)
    (ctx : ParseContext) (scan : BodyScan) (stop : BodyStop) (catalog : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let p := machine file ctx (fun c => CatalogDeclarations.lookup c ctx.arrayTypes)
  p.ordinary_scan ⟨text, ctx, catalog, procedures⟩ (applicationOf scan) stop required

theorem body_eq_scan (invocation required text ctx scan stop catalog procedures) :
    body invocation required text ctx scan stop catalog procedures =
      (procedureBodyScan invocation required text ctx scan stop catalog procedures).scan := rfl

/-- The declaration and parameter traversals establish these facts about
the state where the routine's original statement reader starts. -/
structure StatementFrame (file : OriginalFile) (state : ParserState) (count : Nat) : Prop where
  valid : Expressions.ValidState file.prefixBytes state
  scalars : ScalarMetadata.HeaderReady state.scalarNames
  countBound : count ≤ state.scalarNames.length
  names : state.names = []
  noArgument : state.dynamicFirst = 0
  first : file.first ≤ state.position

theorem StatementFrame.context {file state count} (source : StatementFrame file state count) (valid : file.Valid)
    (bodies : Bodies) (procedureEffects : Bool := false) :
    let ctx := {procedurePrefixContext state count with procedureEffects := procedureEffects}
    ReachedContext (file := file) ctx ctx.flow bodies (initializerLengths file.prefixBytes ctx) := by
  let c := {procedurePrefixContext state count with procedureEffects := procedureEffects}
  have ready : ScalarMetadata.ContextReady c.scalarNames c.declarationCount c.elaborating :=
    functionFrame_contextReady count source.valid source.scalars source.countBound
  have names : c.names = [] := source.names
  have bounds : NamesBoundsValid c.names := by
    rw [names]
    intro _ _ found
    simp [Bindings.BindingEnvironment.get] at found
  have sizes : ∀ n ∈ c.names, n.staticLength ≤ maxSourceLength := by rw [names]; intro _ present; cases present
  exact ⟨valid, bounds, ready, fun _ _ => c.flow_join .., modelsRefinement_flow c [] ready.size,
    fun _ => rfl, fun _ _ => rfl, MainPhysical.ordinaryLengths sizes⟩

theorem StatementFrame.local {file state count} (source : StatementFrame file state count) (tables : Visibility.Catalog → Bodies)
    {catalog : Visibility.Catalog} (role : catalog.role = .closedLocal) (procedures : ProcedureBindings.Metadata) (procedureEffects : Bool := false) :
    let ctx := {procedurePrefixContext state count with procedureEffects := procedureEffects}
    (machine file ctx tables).Local ⟨file.prefixBytes, ctx, catalog, procedures⟩ := by
  refine ⟨by simp [role], by simp [role], fun _ => rfl, ?_⟩
  intro names
  apply MainPhysical.ordinaryLengths
  change ∀ info ∈ state.names, info.staticLength ≤ maxSourceLength
  rw [source.names]
  intro _ absent
  cases absent

private theorem emptyLibrary : ({} : PackageBindings.Metadata).Typed := by
  simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]

theorem StatementFrame.entry {file state count} (source : StatementFrame file state count) (valid : file.Valid)
    (tables : Visibility.Catalog → Bodies) {catalog : Visibility.Catalog}
    (role : catalog.role = .closedLocal) (library : catalog.library = {})
    {procedures : ProcedureBindings.Metadata} (earlier : ProcedureBindings.ValidMetadata file.prefixBytes procedures)
    (assigned : Bool) (procedureEffects : Bool := false) :
    let ctx := {procedurePrefixContext state count with procedureEffects := procedureEffects}
    (machine file ctx tables).Entry ⟨file.prefixBytes, ctx, catalog, procedures⟩
      (applicationOf (bodyFor ⟨state, assigned, false⟩ procedureEffects)) := by
  let c := {procedurePrefixContext state count with procedureEffects := procedureEffects}
  have closed : c.hasArguments = false := by change decide (state.dynamicFirst ≠ 0) = false; simp [source.noArgument]
  have model := congrArg (fun ctx : ParseContext => {ctx with scalarNames := c.scalarNames}) (nativeContext_model c closed)
  refine ⟨rfl, model, rfl, source.context valid _ procedureEffects, rfl, source.valid.arrays.1, source.first, source.valid.1, ?_,
    ?_, source.valid.booleans.1, earlier, library ▸ emptyLibrary, .closed role⟩
  · exact ScalarMetadata.initial_compatible ..
  · change (Predicate.initialFacts (c.hasArguments || procedureEffects)).Bounded
    rw [closed, Bool.false_or]
    cases procedureEffects with
    | false => exact Nat.zero_le _
    | true => exact PathFacts.Context.initial_bounded (Nat.le_refl _)

end Silver.ScalarFunctions.Initializers.ClosedPhysical
