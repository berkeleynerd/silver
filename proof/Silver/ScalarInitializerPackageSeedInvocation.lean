module

public import Silver.ScalarInitializerPackageSeedLocal

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageSeed
open Occurrence Compose Compose.Expressions Packages PackageStored PackagePhysical ExpressionFunctions
open ApplicationPackageObjectRows ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageFormalStorage PackageNative

/-- Successful original routine entry and local parsing recover one checked
declaration sequence. Every invocation first binds its actual formals and the
same specification constants, then executes that sequence on its captured state.
Neither semantic initializer acceptance nor an invocation result is assumed. -/
theorem invocation (cells : ArrayBindings.InitializerCells.Storage)
    {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specStart specEnd : SpecificationState} {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    {file : OriginalFile} {globals : ParserState} {h : PackageHeader} {catalog : Visibility.Catalog}
    (valid : file.Valid) (length : file.prefixBytes.length ≤ maxSourceLength)
    (priorState : StateFrame h.signature.info.states globals) (tables : Tables globals)
    (origin : GlobalScalarOrigins specEnd.exports.scalarNames h.signature.info.states globals.scalarNames)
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
    let ctx := context h.signature.info specText.length specEnd.exports h.frame
    let inputs := routineInputs h.signature.info h.item
    let constants := specificationSeeds specRows
    let before := facts h.signature.info specText.length specEnd.exports h.frame inputs constants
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
        let seeded := invocationFrame captured inputs values (constants.map ConstantSeed.initializer)
        checkedInitializeLocals ⟨captured, bindInputs emptyFrame inputs values⟩
          (constants.map ConstantSeed.initializer) = some seeded ∧
        seeded.globals = captured ∧ ∃ out,
          executeDeclarations (packageInputs captured) (freshStores seeded.locals) rows = some out ∧
          after.Fits (packageInputs captured) out ∧
          Trace ctx (packageInputs captured) before (freshStores seeded.locals) rows after out) := by
  dsimp only
  obtain ⟨stored, globalsBefore⟩ := local_state specified specOrder specEmpty rfl rfl rfl
    priorState tables origin window separate extent parsed present typed
  obtain ⟨rows, after, sourceRows, begins, formed, checked, kept, discharged, shapes, reads, callees, _⟩ :=
    locals_elaboration reader cells valid length (Nat.le_refl _) rfl library role safe summaries capacity take
      accepted _ start position stored known globalsBefore
  refine ⟨rows, after, sourceRows, begins, formed, checked, kept, discharged, shapes, reads, callees, ?_⟩
  intro captured values fits actuals
  obtain ⟨seeded, _, same, out, executed, fitted, traced⟩ :=
    source_execution specified specValid specFrame h.frame stateValid bindings fits actuals formed checked
  exact ⟨seeded, same, out, executed, fitted, traced⟩

end Silver.ScalarFunctions.Initializers.PackageSeed
