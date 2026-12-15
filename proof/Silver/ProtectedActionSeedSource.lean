module

public import Silver.ProtectedSpecificationSeeds
public import Silver.ScalarInitializerPackageSeedInvocation

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageSeed.Current
open Occurrence Compose Compose.Expressions Packages PackageStored PackagePhysical ExpressionFunctions
open ApplicationPackageObjectRows ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageFormalStorage PackageNative
open ApplicationPackageFrameLayout ProtectedObjects

/-- Current specification constants seed the physical routine frame. The
private globals retain their own identities and declared ranges. -/
theorem source_rows {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {result : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo result)
    (accepted : result.exports.position ≠ 0)
    {calls : ApplicationPackageRoutineFrame.Calls}
    (body : calls.bodyEnvironment = ScalarExpression.bodyEnvironment)
    (hide : calls.hideOuter = ApplicationPackageFrames.hideOuter)
    (append : calls.appendFormal = appendFormal)
    {text : Source} {globals entered : ParserState} {info : PackageBindings.Metadata} {routine position bound : Nat}
    (prior : StateFrame info.states globals)
    (origin : GlobalScalarOrigins result.exports.scalarNames info.states globals.scalarNames)
    (window : HeaderWindow globals.position position ((formalIndices (info.routineAt routine)).map info.parameterAt))
    (separate : specText.length < globals.position) (extent : position ≤ bound + 1)
    (parsed : ApplicationPackageRoutineFrame.routineFrame calls text globals info routine position = entered)
    (present : entered.position ≠ 0) :
    let entry : SharedRanges := ⟨info.stateSchema.integerRanges,
      inputRangesFrom Integer.emptyRanges (routineInputs info (info.routineAt routine))⟩
    let seeded := seedRanges entry specified.seeds
    ScalarRangeRows info seeded entered.scalarNames ∧ LocalRangesBound bound seeded := by
  let entry : SharedRanges := ⟨info.stateSchema.integerRanges,
    inputRangesFrom Integer.emptyRanges (routineInputs info (info.routineAt routine))⟩
  have loaded := specified.seed_rows accepted entry
  have earlier : ∀ seed ∈ specified.seeds, seed.identity < globals.position :=
    fun seed member => Nat.lt_of_le_of_lt (specified.seed_bounds seed member) separate
  constructor
  · exact routine_frame_seed_rows body hide append prior window parsed present
      (global_seed_rows origin prior.scalarFields loaded (seedRanges_globals _ _))
      (fun formal selected kind => seeded_routine_input window earlier selected kind)
  · apply constant_seeds_bound
    · exact routineInputs_bound window extent Integer.emptyRanges (fun _ _ => rfl)
    · intro seed member
      have := earlier seed member
      have := window.progress
      omega

private theorem source_inputs {info : PackageBindings.Metadata} {item : PackageBindings.Routine} {start cursor : Nat}
    (window : HeaderWindow start cursor ((formalIndices item).map info.parameterAt)) :
    ∀ binding ∈ routineInputs info item, beforeCursor cursor binding.target := by
  intro binding member
  obtain ⟨formal, selected, rfl⟩ := List.mem_map.mp member
  have earlier := (window.entries formal ((chosen_sublist false info _).subset selected)).2
  cases kind : formal.kind <;> simpa only [formalInput, kind, beforeCursor] using earlier

theorem source {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {result : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo result)
    (accepted : result.exports.position ≠ 0)
    {calls : ApplicationPackageRoutineFrame.Calls}
    (body : calls.bodyEnvironment = ScalarExpression.bodyEnvironment)
    (hide : calls.hideOuter = ApplicationPackageFrames.hideOuter)
    (append : calls.appendFormal = appendFormal)
    {text : Source} {globals entered : ParserState} {info : PackageBindings.Metadata} {routine position bound : Nat}
    (prior : StateFrame info.states globals) (tables : Tables globals)
    (origin : GlobalScalarOrigins result.exports.scalarNames info.states globals.scalarNames)
    (window : HeaderWindow globals.position position ((formalIndices (info.routineAt routine)).map info.parameterAt))
    (separate : specText.length < globals.position) (extent : position ≤ bound + 1)
    (parsed : ApplicationPackageRoutineFrame.routineFrame calls text globals info routine position = entered)
    (present : entered.position ≠ 0) :
    let inputs := routineInputs info (info.routineAt routine)
    let ctx := context info specText.length result.exports entered
    let initial := facts info specText.length result.exports entered inputs specified.seeds
    PackageStored.Stored bound info ctx (initializationContext entered 0 0) initial ∧ Frontier entered.position initial ∧
    FrameOrder entered ∧
      ∀ i, 0 < i → i ≤ info.states.length → (info.stateAt i).name.first < entered.position := by
  dsimp only
  obtain ⟨rows, bounded⟩ := source_rows specified accepted body hide append prior origin
    window separate extent parsed present
  have localFrame := routineFrame_source body hide append prior window parsed present
  obtain ⟨_, retained, installed⟩ := routineFrame_tables hide append parsed present
  have cursor : entered.position = position := installed.position.trans retained.position
  have closed : Closed entered := parsed ▸ routineFrame_closed hide append tables (parsed ▸ present)
  have sourceOrder := localFrame.source.order
  obtain ⟨flags, future⟩ := stored specText.length result.exports entered _ _ bound sourceOrder closed.toTables
    (cursor ▸ source_inputs window) (cursor ▸ Nat.lt_of_lt_of_le separate window.progress)
    (cursor ▸ extent) specified.seed_bounds rows bounded
  exact ⟨flags, future, sourceOrder, fun i positive active =>
    localFrame.source.statesBefore _ (info.stateAt_mem i positive active)⟩

theorem local_state {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {result : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo result)
    (accepted : result.exports.position ≠ 0)
    {calls : ApplicationPackageRoutineFrame.Calls}
    (body : calls.bodyEnvironment = ScalarExpression.bodyEnvironment)
    (hide : calls.hideOuter = ApplicationPackageFrames.hideOuter)
    (append : calls.appendFormal = appendFormal)
    {text : Source} {globals entered : ParserState} {info : PackageBindings.Metadata} {routine position bound : Nat}
    (prior : StateFrame info.states globals) (tables : Tables globals)
    (origin : GlobalScalarOrigins result.exports.scalarNames info.states globals.scalarNames)
    (window : HeaderWindow globals.position position ((formalIndices (info.routineAt routine)).map info.parameterAt))
    (separate : specText.length < globals.position) (extent : position ≤ bound + 1)
    (parsed : ApplicationPackageRoutineFrame.routineFrame calls text globals info routine position = entered)
    (present : entered.position ≠ 0) (typed : ApplicationPackageFrames.StateType entered) :
    let ctx := context info specText.length result.exports entered
    let initial := facts info specText.length result.exports entered (routineInputs info (info.routineAt routine)) specified.seeds
    LocalState bound info ctx entered initial ∧
      ∀ i, 0 < i → i ≤ info.states.length → (info.stateAt i).name.first < entered.position := by
  obtain ⟨stored, frontier, ordered, stateRows⟩ := source specified accepted body hide append
    prior tables origin window separate extent parsed present
  have closed : Closed entered := parsed ▸ routineFrame_closed hide append tables (parsed ▸ present)
  refine ⟨⟨stored, closed.toTables, typed.scalarCount, ?_, frontier⟩, stateRows⟩
  exact ⟨fun row member => ordered.1.before _ (List.mem_map_of_mem member),
    fun row member => ordered.2.before _ (List.mem_map_of_mem member)⟩

/-- Loading the exact Current constants and then the source-selected local
declarations succeeds for every fitting private frame and actual input list. -/
theorem source_execution {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {result : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo result)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    {info : PackageBindings.Metadata} (entered : ParserState) {routine : Nat}
    (valid : info.stateSchema.Valid) (bindings : ∀ item ∈ routineInputs info (info.routineAt routine), item.Valid)
    {globals : Frame} (captured : info.stateSchema.Fits globals) {values : List Value}
    (actuals : ArgumentsFit ((routineInputs info (info.routineAt routine)).map InputBinding.domain) values)
    {items : List Declaration} {final : Facts}
    (formed : Formed (context info specText.length result.exports entered)
      (facts info specText.length result.exports entered (routineInputs info (info.routineAt routine)) specified.seeds) items)
    (admitted : checkDeclarations (context info specText.length result.exports entered)
      (facts info specText.length result.exports entered (routineInputs info (info.routineAt routine)) specified.seeds) items = some final) :
    let inputs := routineInputs info (info.routineAt routine)
    let seeds := specified.seeds.map ConstantSeed.initializer
    let seeded := invocationFrame globals inputs values seeds
    let ctx := context info specText.length result.exports entered
    let initial := facts info specText.length result.exports entered inputs specified.seeds
    checkedInitializeLocals ⟨globals, bindInputs emptyFrame inputs values⟩ seeds = some seeded ∧
      seeded = specified.seeds.foldl (fun state seed => state.write (.local seed.initializer.target) seed.value)
        ⟨globals, bindInputs emptyFrame inputs values⟩ ∧ seeded.globals = globals ∧ ∃ out,
      executeDeclarations (packageInputs globals) (freshStores seeded.locals) items = some out ∧
      final.Fits (packageInputs globals) out ∧
      Trace ctx (packageInputs globals) initial (freshStores seeded.locals) items final out := by
  dsimp only
  obtain ⟨_, checked, same, start⟩ := execution specText.length result.exports entered valid captured
    bindings actuals (specified.seeds_valid specValid specTyped)
  obtain ⟨out, done, fits, _, trace⟩ := ordered_execution (packageInputs_fit valid captured _ _) formed admitted start
  exact ⟨checked, concrete _ _, same, out, done, fits, trace⟩

/-- The accepted local reader supplies one declaration sequence, and the
Current source constants initialize every invocation of that same sequence.
Callable semantics remains the explicit earlier-prefix contract. -/
theorem invocation (cells : ArrayBindings.InitializerCells.Storage)
    {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {result : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo result)
    (acceptedSpec : result.exports.position ≠ 0) (specValid : ValidText specText) (specTyped : specInfo.Typed)
    {file : OriginalFile} {globals : ParserState} {h : PackageHeader} {catalog : Visibility.Catalog}
    (valid : file.Valid) (length : file.prefixBytes.length ≤ maxSourceLength)
    (priorState : StateFrame h.signature.info.states globals) (tables : Tables globals)
    (origin : GlobalScalarOrigins result.exports.scalarNames h.signature.info.states globals.scalarNames)
    (window : HeaderWindow globals.position h.signature.header.position
      ((formalIndices h.item).map h.signature.info.parameterAt))
    (separate : specText.length < globals.position)
    (extent : h.signature.header.position ≤ file.prefixBytes.length + 1)
    (parsed : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame)
    (present : h.frame.position ≠ 0) (typed : ApplicationPackageFrames.StateType h.frame)
    (start : file.first ≤ h.frame.position) (position : h.frame.position ≤ file.prefixBytes.length + 1)
    (library : catalog.library = h.signature.info) (role : catalog.role = .packageRoutine ∨ catalog.role = .protectedAction)
    {prior : Prefix} (safe : prior.Valid h.signature.info.stateSchema)
    (summaries : prior.StoredReads h.signature.info)
    (capacity : h.signature.info.states.length ≤ PackageBindings.maxStates)
    (known : SameDeclarations (CatalogDeclarations.lookup catalog h.frame.arrayNames.types)
      (prior.bodies (initialState h.signature.info.stateSchema)))
    (stateValid : h.signature.info.stateSchema.Valid)
    (bindings : ∀ item ∈ routineInputs h.signature.info h.item, item.Valid)
    {c : OrdinaryCalls} (take : c.primitives.takeToken = tokenAfter) {final : InitializationFrame}
    (accepted : enteredLocals (withObjects file length reader cells c) file.prefixBytes h catalog
      {frame := h.frame} = some final) :
    let ctx := context h.signature.info specText.length result.exports h.frame
    let inputs := routineInputs h.signature.info h.item
    let before := facts h.signature.info specText.length result.exports h.frame inputs specified.seeds
    ∃ rows after,
      LocalDeclarations file file.prefixBytes.length (withObjects file length reader cells c) h catalog prior ctx
        {frame := h.frame} before rows final ∧
      fixedAfter file.prefixBytes final.frame.position "begin" true ≠ 0 ∧
      Formed ctx before rows ∧ checkDeclarations ctx before rows = some after ∧
      LocalState file.prefixBytes.length h.signature.info ctx final.frame after ∧
      Predicate.discharged (initializerChecks ctx before rows) = true ∧
      (∀ d ∈ rows, d.PackageShape prior) ∧
      (∀ cell ∈ packageInitializerReads prior rows, cell ∈ h.signature.info.effectCells final.reads) ∧
      final.frame.directCallees = packageInitializerCallees h.frame.directCallees rows ∧
      (∀ (captured : Frame) (values : List Value), h.signature.info.stateSchema.Fits captured →
        ArgumentsFit (inputs.map InputBinding.domain) values →
        let seeded := invocationFrame captured inputs values (specified.seeds.map ConstantSeed.initializer)
        checkedInitializeLocals ⟨captured, bindInputs emptyFrame inputs values⟩
          (specified.seeds.map ConstantSeed.initializer) = some seeded ∧
        seeded.globals = captured ∧ ∃ out,
          executeDeclarations (packageInputs captured) (freshStores seeded.locals) rows = some out ∧
          after.Fits (packageInputs captured) out ∧
          Trace ctx (packageInputs captured) before (freshStores seeded.locals) rows after out) := by
  dsimp only
  obtain ⟨stored, globalsBefore⟩ := local_state specified acceptedSpec rfl rfl rfl
    priorState tables origin window separate extent parsed present typed
  obtain ⟨rows, after, sourceRows, begins, formed, checked, kept, discharged, shapes, reads, callees, _⟩ :=
    locals_elaboration reader cells valid length (Nat.le_refl _) rfl library role safe summaries capacity take
      accepted _ start position stored known globalsBefore
  refine ⟨rows, after, sourceRows, begins, formed, checked, kept, discharged, shapes, reads, callees, ?_⟩
  intro captured values fits actuals
  obtain ⟨seeded, _, same, out, executed, fitted, traced⟩ :=
    source_execution specified specValid specTyped h.frame stateValid bindings fits actuals formed checked
  exact ⟨seeded, same, out, executed, fitted, traced⟩

end Silver.ScalarFunctions.Initializers.PackageSeed.Current
