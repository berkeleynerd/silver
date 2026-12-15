module

public import Silver.ProtectedCompletion
public import Silver.ProtectedActionStatements
public import Silver.ScalarControlPackageEntry
public import Silver.ScalarControlPackageBlockShape
public import Silver.ScalarControlApplicationSourceBody

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ApplicationPackageFrameLayout Initializers

abbrev context (state : InitializationFrame) : ParseContext := PackageBody.context state

def input (state : InitializationFrame) : ApplicationScan :=
  {scan := bodyFor ⟨state.frame, state.initialized, false⟩ false
   allowProcedureCalls := false
   reads := state.reads
   directCallees := unionCallees state.frame.directCallees state.prefixCallees
   acquiresProtected := state.prefixAcquires}

def scope (file : OriginalFile) (h : PackageHeader) (state : InitializationFrame) : Ordinary.Scope :=
  ⟨file.prefixBytes, context state, h.catalog, {}⟩

theorem locked_role {h : PackageHeader} (locked : h.inAction = true) :
    h.catalog.role = .protectedAction := by
  simp only [PackageHeader.catalog, locked, ↓reduceIte]

theorem effects_disabled {h : PackageHeader} (locked : h.inAction = true) :
    h.allowsEffects = false := by
  simp only [PackageHeader.allowsEffects, locked, Bool.not_true, Bool.and_false]

/-- These are the exact inputs of the current completion after its original
declaration and output-prefix passes. Prefix masks are retained unchanged. -/
theorem current_input (calls : Completion.Calls) (h : PackageHeader) (state : InitializationFrame)
    (locked : h.inAction = true) (body : calls.ordinary.primitives.bodyFor = Predicate.bodyFor) :
    Completion.input calls h state = input state := by
  simp only [Completion.input, effects_disabled locked, body]
  rfl

theorem current_context (calls : Completion.Calls) (h : PackageHeader) (state : InitializationFrame)
    (locked : h.inAction = true) (reader : calls.ordinary.primitives.contextFor = Predicate.contextFor) :
    Completion.context calls h state = context state := by
  simp only [Completion.context, completionContextOf, effects_disabled locked, reader]
  rfl

theorem initial_flow (state : InitializationFrame) :
    (context state).flow (input state).scan.facts = initialFlow (context state) := by
  simp only [input, bodyFor, Bool.or_false]
  rfl

theorem family {file h state} (frame : PackageBody.Frame file h state)
    (tables : Visibility.Catalog → Bodies) :
    Application.Family (PackageBody.machine file (context state) h.catalog tables) (scope file h state) := by
  refine ⟨?_, fun _ => frame.bounds, fun _ => rfl, ?_, ?_⟩
  · intro impossible
    cases held : h.inAction <;> simp [scope, PackageHeader.catalog, held] at impossible
  · intro names
    apply MainPhysical.ordinaryLengths
    change ∀ name ∈ state.frame.names, name.staticLength ≤ maxSourceLength
    rw [frame.closed.names]
    intro name absent
    cases absent
  · intro _ names
    dsimp only
    intro slot _ _
    apply Application.length_compare_targets
    intro facts position result parsed
    cases parsed with
    | comparison => exact ⟨_, _, _, rfl⟩

/-- The original action keeps its private global layout and starts every
readable component at its declared range. Its distinct role is retained in
the caller frame, and both native effect permissions are disabled. -/
theorem entry {file h state} (frame : PackageBody.Frame file h state)
    (valid : file.Valid) (locked : h.inAction = true) (tables : Visibility.Catalog → Bodies) :
    (PackageBody.machine file (context state) h.catalog tables).Entry (scope file h state) (input state) := by
  let c := context state
  have model : ((PackageBody.machine file c h.catalog tables).native (scope file h state)).model = c :=
    congrArg (fun ctx : ParseContext => {ctx with scalarNames := c.scalarNames})
      (ClosedPhysical.nativeContext_model c frame.closed_context.noArguments)
  refine ⟨rfl, model, rfl, frame.statementFrame.context valid _ false, rfl, frame.valid.arrays.1,
    frame.first, frame.valid.1, ScalarMetadata.initial_compatible .., ?_, frame.valid.booleans.1,
    ProcedureBindings.valid_empty _, frame.typed, ?_⟩
  · exact Adapter.initialFacts_bounded _
  · change ProcedureCallNative.CallerFrame
      ⟨file.text, ((PackageBody.machine file c h.catalog tables).native (scope file h state)).model,
        h.catalog, {}, input state⟩ (layout file.prefixBytes.length h.signature.info c)
    rw [model]
    apply ProcedureCallNative.CallerFrame.protectedAction file.prefixBytes.length (locked_role locked)
      frame.declarations frame.fields.bodyEnvironment
    intro slot _ _ _
    exact congrFun (congrArg Flow.scalars
      (ExpressionFunctions.initialFlow_declared (context state) frame.closed_context.noArguments rfl)) slot

theorem prior {file h state} (frame : PackageBody.Frame file h state) :
    Application.PriorStates (scope file h state) (input state) := fun _ => frame.earlier

/-- A positive current action scan produces its finite original source tree.
The executed role and permission guards exclude loops and procedure calls,
and the closed scalar context excludes observable body output. -/
theorem body_restrictions {file h state} (frame : PackageBody.Frame file h state)
    (valid : file.Valid) (locked : h.inAction = true) (tables : Visibility.Catalog → Bodies)
    (stop : BodyStop) (required : Bool)
    (accepted : (Application.body (PackageBody.machine file (context state) h.catalog tables)
      (scope file h state) (input state) stop required).scan.position ≠ 0) :
    let machine := PackageBody.machine file (context state) h.catalog tables
    let result := Application.body machine (scope file h state) (input state) stop required
    ∃ code, Application.SourceTrace machine (scope file h state) (input state) result code ∧
      Composition file (context state) h.catalog (tables h.catalog)
        (layout file.prefixBytes.length h.signature.info (context state))
        (initializerLengths file.prefixBytes (context state)) (input state) code result ∧
      ActionControl.LoopFree code ∧ code.NoProcedures ∧ code.Silent ∧ code.PackageShape ∧
      actionBlock code = true := by
  let machine := PackageBody.machine file (context state) h.catalog tables
  have entered := entry frame valid locked tables
  obtain ⟨code, original, source, traits, trace⟩ :=
    Application.body_source machine (family frame tables) entered (prior frame) accepted
  have loops := ActionControl.source_loop_free (locked_role locked) original
  have procedures := traits.2.2.1 (.inl rfl)
  have silent := source.silent frame.closed_context.pure frame.closed_context.noArguments rfl traits.1
  refine ⟨code, original, source, loops, procedures, silent,
    trace.package_shape frame.closed_context (fun c => PackageReaderShapes.lengths file.prefixBytes c), ?_⟩
  apply ActionStatements.block trace frame.closed_context (locked_role locked) _ _ loops procedures silent
  · change ((context state).hasArguments || false) = false
    rw [frame.closed_context.noArguments]
    rfl
  · exact ActionExpressions.lengths frame.closed_context.noNames

end Silver.Packages.ProtectedObjects.ActionSource
