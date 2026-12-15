module

public import Silver.ProtectedActionPreludeSource
public import Silver.ProtectedOrdinaryOutputInvocation
public import Silver.ProtectedOrdinaryOutputFrames

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackageRoutineSources ApplicationPackageObjectRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative Initializers
open ActionSource

/-- The Current initializer retains the physical declaration rows and the
exact scalar/getter output rows, including their acquisition accumulator. -/
structure PreludeSource (code : Initialization) (file : OriginalFile) (c : OrdinaryCalls) (h : PackageHeader)
    (locals ready : InitializationFrame) (specText : Source) (specEnd : SpecificationState)
    (seeds : List ConstantSeed) (p : Prefix) (schema : StateSchema) : Prop where
  declarations : let ctx := PackageSeed.context h.signature.info specText.length specEnd.exports h.frame
    let entry := PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame (routineInputs h.signature.info h.item) seeds
    PackagePhysical.LocalDeclarations file file.prefixBytes.length c h h.catalog p ctx {frame := h.frame} entry code.declarations locals
  outputs : let s := begun c file.prefixBytes locals
    ∃ rows evaluated, code.outputs = rows.map OrdinaryOutputs.Row.original ∧
      OrdinaryOutputs.OutputsAt file h.signature.info h.catalog (p.bodies (initialState schema))
        (formalIndices h.item) s rows evaluated ∧
      Stored evaluated.frame ready.frame (chosen true h.signature.info (formalIndices h.item)) ∧
      ready.prefixAcquires = OrdinaryOutputs.prefixAcquires false rows
  visible : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item))
    (begun c file.prefixBytes locals).frame
  bounded : (begun c file.prefixBytes locals).frame.position ≤ file.prefixBytes.length + 1
  callees : locals.frame.directCallees = packageInitializerCallees h.frame.directCallees code.declarations
  outputCallees : ready.prefixCallees = outputPrefixCallees emptyRoutineSet code.outputs
  frameCallees : ready.frame.directCallees = locals.frame.directCallees

theorem PreludeSource.enter_eq_frozen {code file c h locals ready text last seeds p schema}
    (original : PreludeSource code file c h locals ready text last seeds p schema)
    (globals : ScalarFunctions.Frame) (args : List ScalarFunctions.Value) :
    code.enter file h (begun c file.prefixBytes locals) seeds p globals args =
      code.frozenEnter file h (begun c file.prefixBytes locals) seeds p globals args := by
  obtain ⟨rows, evaluated, equal, source, _, _⟩ := original.outputs
  dsimp only [Initialization.enter, Initialization.frozenEnter]
  rw [equal]
  congr 1
  funext stores
  simpa only [Option.map_eq_bind, Option.bind_eq_bind, Option.pure_def, Function.comp_def] using
    source.sequential_eq original.visible original.bounded (p.bodies globals) (PackagePhysical.runtime globals stores)

theorem PreludeSource.layout {code file c h locals ready text last seeds p schema}
    (original : PreludeSource code file c h locals ready text last seeds p schema)
    (frame : PackageBody.Frame file h ready) :
    (layout file.prefixBytes.length h.signature.info (PackageBody.context ready)).Context
      h.signature.info.stateSchema (PackageBody.context ready).analysis := by
  obtain ⟨rows, evaluated, _, source, stored, _⟩ := original.outputs
  have preceding := original.visible.reposition source.preserves_context.2
  rw [← source.fields] at preceding
  exact preceding.outputs_context ⟨ready.frame, false, false⟩ file.prefixBytes.length 0 stored
    frame.valid.1 frame.valid.2.2.2.2.2.1.1

/-- Binding the same inputs and specification constants, running the local
declarations, then evaluating and installing the output initializers yields
equal invocation locals on the stored footprint. -/
theorem PreludeSource.agrees {file : OriginalFile} {c : OrdinaryCalls} {h : PackageHeader} {locals ready : InitializationFrame}
    {code : Initialization} {seeds : List ConstantSeed} {p : Prefix} {schema : StateSchema} {cells : List Cell}
    {static : Bodies} {text last}
    (original : PreludeSource code file c h locals ready text last seeds p schema)
    (valid : p.Valid schema)
    (declared : ∀ d ∈ code.declarations, d.PackageShape p)
    (localReads : ∀ cell ∈ packageInitializerReads p code.declarations, cell ∈ cells)
    (checked : ∀ row ∈ code.outputs, CheckedOutput file (context (begun c file.prefixBytes locals)) static row)
    (contexts : ∀ row ∈ code.outputs, procedurePrefixContext row.frame 0 = context (begun c file.prefixBytes locals))
    (outputCells : ∀ cell ∈ code.outputs.flatMap (outputReads file.prefixBytes.length h.signature.info p), cell ∈ cells)
    {left right : ScalarFunctions.Frame} (leftFit : schema.Fits left) (rightFit : schema.Fits right)
    {args first second} (same : EqualOn cells left right)
    (a : code.enter file h (begun c file.prefixBytes locals) seeds p left args = some first)
    (b : code.enter file h (begun c file.prefixBytes locals) seeds p right args = some second) : first.Agrees cells second := by
  rw [original.enter_eq_frozen] at a b
  let bound := bindInputs Initializers.emptyFrame (routineInputs h.signature.info h.item) args
  have seeded := constantSeeds_agree (left := ⟨left, bound⟩) (right := ⟨right, bound⟩) ⟨same, rfl⟩ seeds
  let start (g : ScalarFunctions.Frame) := invocationFrame g (routineInputs h.signature.info h.item) args (seeds.map ConstantSeed.initializer)
  have locals : (start right).locals = (start left).locals := seeded.locals
  obtain ⟨ls, lrun, later⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨rs, rrun, finish⟩ := Option.bind_eq_some_iff.mp b
  change executeDeclarations (packageInputs right) (freshStores (start right).locals) code.declarations = some rs at rrun
  rw [locals] at rrun
  rw [package_initializers_agree (left := packageInputs left) (right := packageInputs right) valid declared leftFit rightFit
    rfl rfl (same.mono localReads)] at rrun
  have stores : rs = ls := Option.some.inj (rrun.symm.trans lrun)
  subst rs
  obtain ⟨lv, lvalues, lbound⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨rv, rvalues, rbound⟩ := Option.bind_eq_some_iff.mp finish
  have values := OrdinaryOutputs.output_evaluation_agrees valid checked contexts outputCells leftFit rightFit same ls
  have equal : rv = lv := Option.some.inj (rvalues.symm.trans (values.trans lvalues))
  subst rv
  cases lbound
  cases rbound
  exact ⟨⟨same, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Current source acceptance selects one local-declaration/output prelude.
Its checks and execution cover every private state and formal vector, without
requiring an ordinary-package source history or a valid caller input flag. -/
theorem invocation_start {file : OriginalFile} {length reader cells base globals info locals ready}
    {specText : Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (header : HeaderSource file.prefixBytes globals info)
    {env : Statements.Environment} (prior : PrefixFacts info env.functions env.library)
    (noLocals : env.functions.locals = []) (schemaValid : info.stateSchema.Valid)
    (started : file.first ≤ globals.position) (room : info.completed < info.routines.length)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
        file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info
      let calls := PackageReaders.completionCalls file length reader cells base
      Completion.installOutputs calls file.prefixBytes h h.catalog
        (begun calls.ordinary file.prefixBytes locals) = some ready)
    (checked : (PackageReaders.completionCalls file length reader cells base).ordinary.primitives.validState
      file.prefixBytes ready.frame = true) :
    let h := packageHeader file.prefixBytes globals info
    let c := PackageBody.ordinaryCalls file length reader cells base
    let s := begun c file.prefixBytes locals
    let seeds := specified.seeds
    let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
      (routineInputs h.signature.info h.item) seeds
    let static := env.functions.bodies (initialState info.stateSchema)
    ∃ code : Initialization,
      PreludeSource code file c h locals ready specText (exportView specResult) seeds env.functions info.stateSchema ∧
      Formed ctx first code.declarations ∧
      discharged (initializerChecks ctx first code.declarations ++ OutputPrefix.schemas s.frame 0 static code.outputs) = true ∧
      (∀ d ∈ code.declarations, d.PackageShape env.functions) ∧
      (∀ cell ∈ packageInitializerReads env.functions code.declarations, cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∀ row ∈ code.outputs, CheckedOutput file (PackageBody.context s) static row) ∧
      (∀ cell ∈ code.outputs.flatMap (outputReads file.prefixBytes.length h.signature.info env.functions),
        cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∀ row ∈ code.outputs, procedurePrefixContext row.frame 0 = PackageBody.context s) ∧
      ∀ captured, info.stateSchema.Fits captured → ∀ args,
        ArgumentsFit (h.item.signature h.signature.info).inputTypes args →
        ∃ state, code.enter file h s seeds env.functions captured args = some state ∧
          state.Fits (PackageBody.context ready)
            (layout file.prefixBytes.length h.signature.info (PackageBody.context ready)) info.stateSchema
            (initialFlow (PackageBody.context ready)) := by
  let h := packageHeader file.prefixBytes globals info
  let c := PackageBody.ordinaryCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  have framed := packageHeader_frame size history.reader history.typed
  have metadata := readSignature_completion_typed size globals history.reader info history.typed
  have frames := header_local_frames size header framed started decls
  have entry := frames.output_entry (length := length) (reader := reader) (cells := cells) (base := base)
    metadata (header.states ▸ history.declarations) (header.states ▸ history.bounds)
  have final := OrdinarySource.reached_frame frames size metadata (header.states ▸ history.declarations)
    (header.states ▸ history.bounds) outputs checked
  obtain ⟨decls', _, sourceRows, formed, _, dischargedLocals, shapes, localReads, localCallees, localsRan⟩ :=
    local_invocation (.package specified) acceptedSpec specValid specTyped valid size history header prior noLocals
      schemaValid started room decls
  obtain ⟨known, stored, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room s
  obtain ⟨rows, evaluated, sequence, installed, checkedRows, carried, readRows,
      outputCallees, outputAcquires, frameCallees, dischargedRows, evalRows⟩ :=
    OrdinaryOutputs.output_invocation valid entry (by
      have tables := readSignature_tables file.prefixBytes globals info
      have count := congrArg Metadata.completed (readSignature_exec file.prefixBytes globals info true).retains_fields
      change h.signature.info.completed = info.completed at count
      rw [count]
      change info.completed ≤ (readSignature file.prefixBytes globals info true).info.routines.length
      rw [tables.lengths.2]
      exact Nat.le_of_lt room) prior.valid stored known decls outputs
  let code : Initialization := ⟨decls', rows.map OrdinaryOutputs.Row.original⟩
  have startAt : locals.frame.position ≤ s.frame.position :=
    Nat.le_of_lt (fixed_window (by decide) frames.begins).1
  have boundRows : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) s.frame :=
    frames.source.reposition startAt
  have before := boundRows.reposition sequence.preserves_context.2
  rw [← sequence.fields] at before
  have closed : ApplicationPackageRoutineClosedFrames.Closed evaluated.frame := by
    rw [sequence.fields]
    exact ⟨⟨entry.closed.dynamicFirst, entry.closed.names, entry.closed.arrayNames⟩, entry.closed.pure⟩
  have original : PreludeSource code file c h locals ready specText (exportView specResult)
      specified.seeds env.functions info.stateSchema :=
    ⟨sourceRows, ⟨rows, evaluated, rfl, sequence, installed, outputAcquires⟩, boundRows, entry.valid.1,
      localCallees, outputCallees, frameCallees⟩
  refine ⟨code, original, formed, ?_, shapes, fun cell member => carried cell (localReads cell member),
    checkedRows, readRows, sequence.row_context, ?_⟩
  · dsimp only [Specification.ActionSeeds.seeds] at dischargedLocals
    rw [discharged_append, dischargedLocals, dischargedRows]; rfl
  · intro captured fitting args allowed
    obtain ⟨_, stores, executed, _, preFit⟩ := localsRan captured args fitting allowed
    let pre := PackagePhysical.runtime captured stores
    have atInput : pre.Fits (PackageBody.context s) (layout file.prefixBytes.length h.signature.info (PackageBody.context s))
        info.stateSchema (initialFlow (PackageBody.context s)) := preFit
    obtain ⟨values, read, typed⟩ := evalRows pre atInput
    have installedFit := bindOutputs_fits before installed closed final.closed (s := pre)
      (by rwa [sequence.preserves_context.1]) typed
    refine ⟨_, ?_, installedFit⟩
    rw [original.enter_eq_frozen]
    exact Option.bind_eq_some_iff.mpr ⟨stores, executed, Option.bind_eq_some_iff.mpr ⟨values, read, rfl⟩⟩

end Silver.Packages.ProtectedObjects.OrdinarySource
