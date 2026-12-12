module

public import Silver.ScalarControlPackageOutputAssignments

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageFrameLayout ApplicationPackageFormalStorage
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageObjectRows
open ApplicationPackageRoutineSources ExpressionFunctions ExpressionFunctions.PackageNative Initializers

structure Initialization where
  declarations : List Declaration
  outputs : List OutputPrefix.Row

/-- The initializer and output lists use their physical declaration and
assignment cursors even when the package routine is never invoked. -/
structure Initialization.Original (code : Initialization) (file : OriginalFile) (c : OrdinaryCalls) (h : PackageHeader)
    (locals ready : InitializationFrame) (specText : Source) (specEnd : SpecificationState)
    (seeds : List ConstantSeed) (p : Prefix) (schema : StateSchema) : Prop where
  declarations : let ctx := PackageSeed.context h.signature.info specText.length specEnd.exports h.frame
    let entry := PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame (routineInputs h.signature.info h.item) seeds
    PackagePhysical.LocalDeclarations file file.prefixBytes.length c h h.catalog p ctx {frame := h.frame} entry code.declarations locals
  outputs : let s := begun c file.prefixBytes locals
    ∃ evaluated, OutputsAt file h.signature.info h.catalog (p.bodies (initialState schema)) (formalIndices h.item) s code.outputs evaluated ∧
      Stored evaluated.frame ready.frame (chosen true h.signature.info (formalIndices h.item))
  visible : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item))
    (begun c file.prefixBytes locals).frame
  bounded : (begun c file.prefixBytes locals).frame.position ≤ file.prefixBytes.length + 1
  callees : locals.frame.directCallees = packageInitializerCallees h.frame.directCallees code.declarations
  outputCallees : ready.prefixCallees = outputPrefixCallees emptyRoutineSet code.outputs
  frameCallees : ready.frame.directCallees = locals.frame.directCallees

theorem Initialization.Original.input_callees {code file c h locals ready text last seeds p schema}
    (source : Original code file c h locals ready text last seeds p schema) :
    (input h ready).directCallees = unionCallees
      (packageInitializerCallees h.frame.directCallees code.declarations)
      (outputPrefixCallees emptyRoutineSet code.outputs) := by
  change unionCallees ready.frame.directCallees ready.prefixCallees = _
  rw [source.frameCallees, source.callees, source.outputCallees]

theorem Initialization.Original.unique {a b file c h locals ready text last seeds p schema}
    (one : Original a file c h locals ready text last seeds p schema)
    (two : Original b file c h locals ready text last seeds p schema) : a = b := by
  have decls := (one.declarations.unique two.declarations).1
  obtain ⟨_, first, _⟩ := one.outputs
  obtain ⟨_, second, _⟩ := two.outputs
  have outs := (first.unique second).1
  cases a
  cases b
  cases decls
  cases outs
  rfl

/-- The frozen normal form used by the existing range and read-footprint
proofs. Original source entry is related to this form below. -/
def Initialization.frozenEnter (code : Initialization) (file : OriginalFile) (h : PackageHeader)
    (s : InitializationFrame) (seeds : List ConstantSeed) (prior : Prefix) (globals : ScalarFunctions.Frame)
    (args : List ScalarFunctions.Value) : Option Statements.Runtime := do
  let first := invocationFrame globals (routineInputs h.signature.info h.item) args (seeds.map ConstantSeed.initializer)
  let stores ← executeDeclarations (packageInputs globals) (freshStores first.locals) code.declarations
  let pre := PackagePhysical.runtime globals stores
  let values ← OutputPrefix.evaluate s.frame 0 (prior.bodies globals)
    (pre.state (layout file.prefixBytes.length h.signature.info (context s))) code.outputs
  return bindOutputs (chosen true h.signature.info (formalIndices h.item)) values pre

/-- Execute the actual leading assignments in order, with each right-hand
side observing the runtime left by the preceding assignment. -/
def Initialization.enter (code : Initialization) (file : OriginalFile) (h : PackageHeader)
    (s : InitializationFrame) (seeds : List ConstantSeed) (prior : Prefix) (globals : ScalarFunctions.Frame)
    (args : List ScalarFunctions.Value) : Option Statements.Runtime := do
  let first := invocationFrame globals (routineInputs h.signature.info h.item) args (seeds.map ConstantSeed.initializer)
  let stores ← executeDeclarations (packageInputs globals) (freshStores first.locals) code.declarations
  OutputPrefix.execute s.frame 0 (prior.bodies globals)
    (layout file.prefixBytes.length h.signature.info (context s)) outputCell code.outputs (PackagePhysical.runtime globals stores)

/-- The physical source and reached layout establish agreement for every
invocation, including uncalled routines and arbitrary captured private state. -/
theorem Initialization.Original.enter_eq_frozen {code file c h locals ready text last seeds p schema}
    (original : Original code file c h locals ready text last seeds p schema)
    (globals : ScalarFunctions.Frame) (args : List ScalarFunctions.Value) :
    code.enter file h (begun c file.prefixBytes locals) seeds p globals args =
      code.frozenEnter file h (begun c file.prefixBytes locals) seeds p globals args := by
  obtain ⟨evaluated, source, _⟩ := original.outputs
  dsimp only [Initialization.enter, Initialization.frozenEnter]
  congr 1
  funext stores
  simpa only [Option.map_eq_bind, Option.bind_eq_bind, Option.pure_def, Function.comp_def] using
    source.sequential_eq original.visible original.bounded (p.bodies globals) (PackagePhysical.runtime globals stores)

private theorem execute_globals {frame count bodies layout target rows before after}
    (ran : OutputPrefix.execute frame count bodies layout target rows before = some after) :
    after.shared.globals = before.shared.globals := by
  induction rows generalizing before with
  | nil => cases ran; rfl
  | cons row rows ih =>
    obtain ⟨value, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih (before := OutputPrefix.writeLocal before (target row) value) rest

theorem Initialization.globals {code file h s seeds p globals args state}
    (ran : Initialization.enter code file h s seeds p globals args = some state) : state.shared.globals = globals := by
  obtain ⟨stores, _, later⟩ := Option.bind_eq_some_iff.mp ran
  exact execute_globals later

/-- One physical completion constructs the invocation prelude. Its checks
cover uncalled routines as well as every legal argument and private frame. -/
theorem invocation_start {file : OriginalFile} {length reader cells base globals info locals ready}
    {specText : Source} {specStart specEnd : SpecificationState} {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    {env : Statements.Environment} (prior : PrefixFacts info env.functions env.library) (noLocals : env.functions.locals = [])
    (schemaValid : info.stateSchema.Valid) (started : file.first ≤ globals.position)
    (room : info.completed < info.routines.length)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready)
    (checked : (ordinaryCalls file length reader cells base).primitives.validState file.prefixBytes ready.frame = true) :
    let h := packageHeader file.prefixBytes globals info
    let s := begun (ordinaryCalls file length reader cells base) file.prefixBytes locals
    let seeds := specificationSeeds specRows
    let ctx := PackageSeed.context h.signature.info specText.length specEnd.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame (routineInputs h.signature.info h.item) seeds
    let static := env.functions.bodies (initialState info.stateSchema)
    ∃ code : Initialization, code.Original file (ordinaryCalls file length reader cells base) h locals ready specText specEnd seeds env.functions info.stateSchema ∧
      Formed ctx first code.declarations ∧
      discharged (initializerChecks ctx first code.declarations ++ OutputPrefix.schemas s.frame 0 static code.outputs) = true ∧
      (∀ d ∈ code.declarations, d.PackageShape env.functions) ∧
      (∀ cell ∈ packageInitializerReads env.functions code.declarations, cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∀ row ∈ code.outputs, CheckedOutput file (context s) static row) ∧
      (∀ cell ∈ code.outputs.flatMap (outputReads file.prefixBytes.length h.signature.info env.functions), cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∃ evaluated, OutputsAt file h.signature.info h.catalog static (formalIndices h.item) s code.outputs evaluated ∧
        Stored evaluated.frame ready.frame (chosen true h.signature.info (formalIndices h.item))) ∧
      ∀ captured, info.stateSchema.Fits captured → ∀ args, ArgumentsFit (h.item.signature h.signature.info).inputTypes args →
        ∃ state, code.enter file h s seeds env.functions captured args = some state ∧
          state.Fits (context ready) (layout file.prefixBytes.length h.signature.info (context ready)) info.stateSchema (initialFlow (context ready)) := by
  let h := packageHeader file.prefixBytes globals info
  let s := begun (ordinaryCalls file length reader cells base) file.prefixBytes locals
  obtain ⟨decls', _, sourceRows, formed, _, dischargedLocals, shapes, localReads, localCallees, localsRan⟩ :=
    invocation_locals specified specValid specFrame specOrder specEmpty valid size history prior noLocals schemaValid started room signed present decls
  obtain ⟨rows, evaluated, source, installed, checkedRows, carried, readRows, outputCallees, frameCallees, dischargedRows, evalRows⟩ :=
    invocation_outputs valid size history prior noLocals started room signed present decls outputs
  let code : Initialization := ⟨decls', rows⟩
  have scope := invocation_local_scope size history signed present decls
  have entry := output_entry size history started signed present decls
  have final := reached_frame size history started signed present decls outputs checked
  have startAt : locals.frame.position ≤ s.frame.position := Nat.le_of_lt (fixed_window (by decide) (local_fields size history started signed present decls).2.2.2).1
  have boundRows : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) s.frame := scope.reposition startAt
  have before := boundRows.reposition source.preserves_context.2
  rw [← source.fields] at before
  have closed : ApplicationPackageRoutineClosedFrames.Closed evaluated.frame := by
    rw [source.fields]
    exact ⟨⟨entry.closed.dynamicFirst, entry.closed.names, entry.closed.arrayNames⟩, entry.closed.pure⟩
  have original : code.Original file (ordinaryCalls file length reader cells base) h locals ready specText specEnd (specificationSeeds specRows) env.functions info.stateSchema :=
    ⟨sourceRows, ⟨evaluated, source, installed⟩, boundRows, entry.valid.1, localCallees, outputCallees, frameCallees⟩
  refine ⟨code, original, formed, ?_, shapes, fun cell member => carried cell (localReads cell member), checkedRows, readRows,
    ⟨evaluated, source, installed⟩, ?_⟩
  · rw [discharged_append, dischargedLocals, dischargedRows]; rfl
  · intro captured fitting args allowed
    obtain ⟨seeded, stores, executed, _, preFit⟩ := localsRan captured args fitting allowed
    let pre := PackagePhysical.runtime captured stores
    have atInput : pre.Fits (context s) (layout file.prefixBytes.length h.signature.info (context s)) info.stateSchema (initialFlow (context s)) := preFit
    obtain ⟨values, read, typed⟩ := evalRows pre atInput
    have installedFit := bindOutputs_fits before installed closed final.closed (s := pre) (by rwa [source.preserves_context.1]) typed
    refine ⟨_, ?_, installedFit⟩
    rw [original.enter_eq_frozen]
    exact Option.bind_eq_some_iff.mpr ⟨stores, executed, Option.bind_eq_some_iff.mpr ⟨values, read, rfl⟩⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
