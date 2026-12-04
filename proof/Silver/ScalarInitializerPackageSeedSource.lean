module

public import Silver.ScalarInitializerPackageSeedEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageSeed
open Occurrence Compose Compose.Expressions Packages PackageStored ApplicationPackageFrameLayout
open ApplicationPackageObjectRows ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageFormalStorage

/-- Each seed writes its original Integer or Boolean value to the defining
source byte. This fold also describes hidden constants and empty specifications. -/
theorem concrete (start : SharedState) (seeds : List ConstantSeed) :
    initializeLocals start (seeds.map ConstantSeed.initializer) =
      seeds.foldl (fun state seed => state.write (.local seed.initializer.target) seed.value) start := by
  induction seeds generalizing start with
  | nil => rfl
  | cons seed rest ih => cases seed <;> exact ih _

private theorem source_inputs {info : PackageBindings.Metadata} {item : PackageBindings.Routine} {start cursor : Nat}
    (window : HeaderWindow start cursor ((formalIndices item).map info.parameterAt)) :
    ∀ binding ∈ routineInputs info item, beforeCursor cursor binding.target := by
  intro binding member
  obtain ⟨formal, selected, rfl⟩ := List.mem_map.mp member
  have earlier := (window.entries formal ((chosen_sublist false info _).subset selected)).2
  cases kind : formal.kind <;> simpa only [formalInput, kind, beforeCursor] using earlier

/-- A successful physical Routine_Frame and its original specification and
header establish the first initializer frame. Its domains include the complete
input formals, all specification seeds and the declared private-state ranges.
No local declaration, body, or sampled argument needs to succeed first. -/
theorem source {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specStart specEnd : SpecificationState} {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    {calls : ApplicationPackageRoutineFrame.Calls}
    (body : calls.bodyEnvironment = ScalarExpression.bodyEnvironment)
    (hide : calls.hideOuter = ApplicationPackageFrames.hideOuter)
    (append : calls.appendFormal = appendFormal)
    {text : Source} {globals entered : ParserState} {info : PackageBindings.Metadata} {routine position bound : Nat}
    (prior : StateFrame info.states globals) (tables : Tables globals)
    (origin : GlobalScalarOrigins specEnd.exports.scalarNames info.states globals.scalarNames)
    (window : HeaderWindow globals.position position ((formalIndices (info.routineAt routine)).map info.parameterAt))
    (separate : specText.length < globals.position) (extent : position ≤ bound + 1)
    (parsed : ApplicationPackageRoutineFrame.routineFrame calls text globals info routine position = entered)
    (present : entered.position ≠ 0) :
    let inputs := routineInputs info (info.routineAt routine)
    let seeds := specificationSeeds specRows
    let ctx := context info specText.length specEnd.exports entered
    let initial := facts info specText.length specEnd.exports entered inputs seeds
    PackageStored.Stored bound info ctx (initializationContext entered 0 0) initial ∧ Frontier entered.position initial ∧
    FrameOrder entered ∧
      ∀ i, 0 < i → i ≤ info.states.length → (info.stateAt i).name.first < entered.position := by
  dsimp only
  obtain ⟨rows, bounded⟩ := source_routine_seed_rows specified specOrder specEmpty body hide append prior origin
    window separate extent parsed present
  have localFrame := routineFrame_source body hide append prior window parsed present
  obtain ⟨_, retained, installed⟩ := routineFrame_tables hide append parsed present
  have cursor : entered.position = position := installed.position.trans retained.position
  have closed : Closed entered := parsed ▸ routineFrame_closed hide append tables (parsed ▸ present)
  have sourceOrder := localFrame.source.order
  obtain ⟨flags, future⟩ := stored specText.length specEnd.exports entered _ _ bound sourceOrder closed.toTables
    (cursor ▸ source_inputs window) (cursor ▸ Nat.lt_of_lt_of_le separate window.progress)
    (cursor ▸ extent) specified.seed_bounds rows bounded
  exact ⟨flags, future, sourceOrder, fun i positive active =>
    localFrame.source.statesBefore _ (info.stateAt_mem i positive active)⟩

/-- Execute the same seeds and following source declarations on every fitting
captured frame and actual list. The checked constant execution precedes the
local initializer trace, keeping its Boolean and Integer values at their
source identities and passing the current globals to nested earlier functions. -/
theorem source_execution {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specStart specEnd : SpecificationState} {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    {info : PackageBindings.Metadata} (entered : ParserState) {routine : Nat}
    (valid : info.stateSchema.Valid) (bindings : ∀ item ∈ routineInputs info (info.routineAt routine), item.Valid)
    {globals : Frame} (captured : info.stateSchema.Fits globals) {values : List Value}
    (actuals : ArgumentsFit ((routineInputs info (info.routineAt routine)).map InputBinding.domain) values)
    {items : List Declaration} {final : Facts}
    (formed : Formed (context info specText.length specEnd.exports entered)
      (facts info specText.length specEnd.exports entered (routineInputs info (info.routineAt routine)) (specificationSeeds specRows)) items)
    (admitted : checkDeclarations (context info specText.length specEnd.exports entered)
      (facts info specText.length specEnd.exports entered (routineInputs info (info.routineAt routine)) (specificationSeeds specRows)) items = some final) :
    let inputs := routineInputs info (info.routineAt routine)
    let seeds := (specificationSeeds specRows).map ConstantSeed.initializer
    let seeded := invocationFrame globals inputs values seeds
    let ctx := context info specText.length specEnd.exports entered
    let initial := facts info specText.length specEnd.exports entered inputs (specificationSeeds specRows)
    checkedInitializeLocals ⟨globals, bindInputs emptyFrame inputs values⟩ seeds = some seeded ∧
      seeded = (specificationSeeds specRows).foldl
        (fun state seed => state.write (.local seed.initializer.target) seed.value)
        ⟨globals, bindInputs emptyFrame inputs values⟩ ∧ seeded.globals = globals ∧ ∃ out,
      executeDeclarations (packageInputs globals) (freshStores seeded.locals) items = some out ∧
      final.Fits (packageInputs globals) out ∧
      Trace ctx (packageInputs globals) initial (freshStores seeded.locals) items final out := by
  dsimp only
  obtain ⟨_, checked, same, start⟩ := execution specText.length specEnd.exports entered valid captured
    bindings actuals (specified.seeds_valid specValid specFrame)
  obtain ⟨out, done, fits, _, trace⟩ := ordered_execution (packageInputs_fit valid captured _ _) formed admitted start
  exact ⟨checked, concrete _ _, same, out, done, fits, trace⟩

end Silver.ScalarFunctions.Initializers.PackageSeed
