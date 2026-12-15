module

public import Silver.ProtectedMainPackage
public import Silver.ScalarExecutableMainBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ApplicationPackages ControlBlocks ExpressionFunctions

/-- Each invocation starts the body with the actual post-declaration slots,
for arbitrary backing endpoints in the unallocated header. The complete
bounds-aware evaluation returns the very same runtime as the original block. -/
def FullSelectedBody.BodyBounds {w file info header arguments before library start after}
    (main : FullSelectedBody w file info header arguments before library start after) : Prop :=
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
theorem FullSelectedBody.BodyBounds.atResult {w file info header arguments before library start after}
    {main : FullSelectedBody w file info header arguments before library start after} (bounds : main.BodyBounds)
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

theorem FullSelectedBody.bodyBoundsAt {w file info header arguments before library start after}
    (main : FullSelectedBody w file info header arguments before library start after)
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
  obtain ⟨result, bound, _⟩ := Executable.fullBlockBounds main.original.source main.original.executableSites main.original.readers
    invocation objects main.original.calls main.original.binders rfl entered
  exact ⟨stores, result, initialized, bound, Executable.run_original bound⟩

attribute [local irreducible] packageDeclarations packageArguments packageHeader

theorem CurrentMain.Reading.bodyBounds {w : ConditionNative.Reached.PhysicalWorkers} {other : ApplicationPackageMain.Calls} {sources : ApplicationUnits.Bundle}
    {exports : ParserState} {info : PackageBindings.Metadata} {prior : Prefix} {library : RoutineLibrary}
    (main : CurrentMain.Reading w other sources exports info prior library)
    (schema : info.stateSchema.Valid) (previous : PackageNative.PrefixFacts info prior library) :
    main.BodyBounds := by
  let file := OriginalFile.packed sources .mainBody
  let header := CurrentMain.headerCursor other sources exports info prior
  let flag := packageArguments (bodyHelpers other) sources exports info
  let read := packageDeclarations (bodyHelpers other) sources exports info
  let start := packageBody sources read
  have first : read = fromHeader file info.stateSchema .empty {} info flag (Cursor.state header) := by unfold read packageDeclarations; rfl
  exact @FullSelectedBody.bodyBoundsAt w file info header flag (freshStores (publicValues exports)) library start
    (fullMainScan file start info) main rfl schema previous.typed previous.localOn previous.validProcedures
    read.control.assignedInFunctions false (congrArg (fun s => bodyEntry file s read.control.assignedInFunctions false) first)


end Silver.ScalarFunctions.Initializers.MainPhysical
