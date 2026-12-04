module

public import Silver.ScalarExecutableBodySource
public import Silver.ScalarExecutableBlockBounds
public import Silver.ScalarInitializerSingleSelectedExecution
public import Silver.ScalarInitializerPackedSelectedExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ApplicationPackages ControlBlocks ExpressionFunctions

/-- Both physical dispatchers retain the exact sites and scope of every
decoded statement, guard, procedure input and counted loop endpoint. -/
theorem BlockAt.executableSites {file start info env after code kind} (block : BlockAt file start info env after code kind) :
    Executable.BlockSites file (contextOf start) code := by
  let scope := statementScope file start info
  let tables := ControlNative.Ordinary.atCatalog (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
    scope.catalog (env.functions.bodies (initialState info.stateSchema))
  let machine := statementMachine file (Adapter.contextOf start) tables
  have lengths : Executable.PhysicalLengths machine := fun _ => rfl
  have model : (machine.native scope).model = scope.ctx := rfl
  cases kind with
  | ordinary => exact Executable.ordinaryBodySites lengths model block.anchored
  | application => exact Executable.applicationBodySites lengths model block.anchored

/-- Each invocation starts the body with the actual post-declaration slots,
for arbitrary backing endpoints in the unallocated header. The complete
bounds-aware evaluation returns the very same runtime as the original block. -/
def SelectedBody.BodyBounds {file info header arguments before library start after kind}
    (main : SelectedBody file info header arguments before library start after kind) : Prop :=
  ∀ (raw : Arguments.Runtime.Arguments) (backing : BoundsStore),
    let args := sourceMainInputs info.stateSchema main.option raw
    let initial : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
    let env : Statements.Environment := ⟨main.final.functions, main.final.procedures, library⟩
    ∃ stores result, executeDeclarations args initial main.rows = some stores ∧
      Executable.run (env.functions.bodies (initialState info.stateSchema)) stores.texts (contextOf start)
        env localLayout (mainRuntime args stores) main.code = some result ∧
      main.code.run (contextOf start) env localLayout (mainRuntime args stores) = some result

/-- Specialize the arbitrary backing store to this compiled Main's ordinary
header. Its bounds-aware evaluation produces the selected observable run. -/
theorem SelectedBody.BodyBounds.atResult {file info header arguments before library start after kind}
    {main : SelectedBody file info header arguments before library start after kind} (bounds : main.BodyBounds)
    (raw : Arguments.Runtime.Arguments) {result} (ran : main.run raw = some result) :
    let args := sourceMainInputs info.stateSchema main.option raw
    let env : Statements.Environment := ⟨main.final.functions, main.final.procedures, library⟩
    ∃ stores, executeDeclarations args before main.rows = some stores ∧
      Executable.run (env.functions.bodies (initialState info.stateSchema)) stores.texts (contextOf start)
        env localLayout (mainRuntime args stores) main.code = some result := by
  obtain ⟨stores, actual, initialized, checked, executed⟩ := bounds raw (TextStore.bounds before.texts)
  obtain ⟨original, read, body⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj (initialized.symm.trans read)
  cases Option.some.inj (executed.symm.trans body)
  exact ⟨stores, initialized, checked⟩

theorem SelectedBody.bodyBoundsAt {file info header arguments before library start after kind}
    (main : SelectedBody file info header arguments before library start after kind)
    (empty : header.facts.texts = fun _ => none)
    (schema : info.stateSchema.Valid) (libraryTyped : library.environment.Typed info.stateSchema)
    (localOn : library.environment.LocalOn library.effects)
    (procedures : library.ValidProcedures info.stateSchema) (assigned output : Bool)
    (selected : start = bodyEntry file (fromHeader file info.stateSchema .empty {} info arguments (Cursor.state header)) assigned output) :
    main.BodyBounds := by
  subst start
  let read := fromHeader file info.stateSchema .empty {} info arguments (Cursor.state header)
  let start := bodyEntry file read assigned output
  let ctx := contextOf start
  let env : Statements.Environment := ⟨main.final.functions, main.final.procedures, library⟩
  intro raw backing
  let args := sourceMainInputs info.stateSchema main.option raw
  let initial : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
  have fit : header.facts.Fits args initial := {main.initialFit raw with texts := by rw [empty]; intro _ _ absent; cases absent}
  have original := main.declarations.replay raw fit
  obtain ⟨stores, initialized, keep⟩ := main.declarations.bodyTextFrame schema raw (main.initialFit raw) empty backing
  obtain ⟨_, _, physical, executed, entered⟩ := original.enter schema assigned output
  cases Option.some.inj (initialized.symm.trans executed)
  have names : ctx.names = main.final.parser.names := (congrArg (fun s : MainPhysical.State => s.control.names) original.physical).symm
  have objects : Executable.TextLayout ctx localLayout info.stateSchema stores.texts args.input :=
    ⟨mainLayout .., fun s h valid => names.symm ▸ keep s h (names ▸ valid)⟩
  have initialInput := sourceMainInputs_fit schema .empty {} main.option raw
  have invocation : Executable.Invocation env info.stateSchema args.input :=
    ⟨original.ready.functions, ⟨original.ready.procedures, libraryTyped, localOn.footprints, procedures⟩, schema, initialInput.printable,
      initialInput.capacity⟩
  obtain ⟨result, bound, _⟩ := Executable.blockBounds main.original.source main.original.executableSites main.original.readers
    invocation objects main.original.calls main.original.binders rfl entered
  exact ⟨stores, result, initialized, bound, Executable.run_original bound⟩

attribute [local irreducible] fromHeader mainScan singleHeader Single.chosenScan

theorem Single.Reading.bodyBounds {text form} (main : Single.Reading text form) : main.BodyBounds :=
  main.bodyBoundsAt rfl ⟨List.Pairwise.nil, fun _ absent => by cases absent⟩
    (SharedEnvironment.empty_typed []) SharedEnvironment.empty_localOn (RoutineLibrary.empty_validProcedures [])
    ((Single.chosenScan text form).assigned || (singleDeclarations text form).control.assignedInFunctions) false rfl

attribute [local irreducible] packageDeclarations packageArguments packageHeader

theorem PackedReading.bodyBounds {other : ApplicationPackageMain.Calls} {sources : ApplicationUnits.Bundle}
    {exports : ParserState} {info : PackageBindings.Metadata} {prior : Prefix} {library : RoutineLibrary}
    (main : PackedReading other sources exports info prior library)
    (schema : info.stateSchema.Valid) (previous : PackageNative.PrefixFacts info prior library) :
    main.BodyBounds := by
  let file := OriginalFile.packed sources .mainBody
  let header := packedHeaderCursor other sources exports info prior
  let flag := packageArguments (bodyHelpers other) sources exports info
  let read := packageDeclarations (bodyHelpers other) sources exports info
  let start := packageBody sources read
  have first : read = fromHeader file info.stateSchema .empty {} info flag (Cursor.state header) := by unfold read packageDeclarations; rfl
  exact @SelectedBody.bodyBoundsAt file info header flag (freshStores (publicValues exports)) library start
    (mainScan file .application start info) .application main rfl schema previous.typed previous.localOn previous.validProcedures
    read.control.assignedInFunctions false (congrArg (fun s => bodyEntry file s read.control.assignedInFunctions false) first)

end Silver.ScalarFunctions.Initializers.MainPhysical
