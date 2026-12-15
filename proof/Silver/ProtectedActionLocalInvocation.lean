module

public import Silver.ProtectedActionPreludeFrames
public import Silver.ProtectedActionSeedSource
public import Silver.ScalarControlPackageInvocation

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackageObjectRows ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative Initializers

/-- Source and native-domain facts at one protected operation. Its visible
rows have scoped origins in public constants or this object's components;
there is no ordinary-package spelling invariant or executable-prefix premise. -/
structure RoutineSources (specText : Source) (constants : ScalarExpression.Environment)
    (text : Source) (globals : ParserState) (info : Metadata) : Prop where
  frame : FrameSource constants info.states globals
  reader : ReaderFrame text globals
  typed : info.Typed
  separated : specText.length < globals.position
  declarations : OrdinaryState.StateNames text info.states
  bounds : ∀ state ∈ info.states, state.declaredBounds.isEmpty = false
  declared : DeclaredFormalModes info
  interfaces : InterfaceDomains info
  exports : ∀ item ∈ info.exports, item.name.first < globals.position

/-- The Current specification's constants and the actual action-local reader
select one declaration sequence that initializes every fitting private store
and every legal formal vector, including operations never called by Main. -/
theorem local_invocation {file : OriginalFile} {length reader cells base globals info locals}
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
    (parsed : let h := packageHeader file.prefixBytes globals info
      enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
        file.prefixBytes h h.catalog {frame := h.frame} = some locals) :
    let h := packageHeader file.prefixBytes globals info
    let inputs := routineInputs h.signature.info h.item
    let seeds := specified.seeds
    let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame inputs seeds
    ∃ rows final,
      PackagePhysical.LocalDeclarations file file.prefixBytes.length (PackageBody.ordinaryCalls file length reader cells base)
        h h.catalog env.functions ctx {frame := h.frame} first rows locals ∧
      Formed ctx first rows ∧ checkDeclarations ctx first rows = some final ∧
      discharged (initializerChecks ctx first rows) = true ∧
      (∀ d ∈ rows, d.PackageShape env.functions) ∧
      (∀ cell ∈ packageInitializerReads env.functions rows, cell ∈ h.signature.info.effectCells locals.reads) ∧
      locals.frame.directCallees = packageInitializerCallees h.frame.directCallees rows ∧
      ∀ captured values, info.stateSchema.Fits captured →
        ArgumentsFit (h.item.signature h.signature.info).inputTypes values →
        let seeded := invocationFrame captured inputs values (seeds.map ConstantSeed.initializer)
        checkedInitializeLocals ⟨captured, bindInputs emptyFrame inputs values⟩ (seeds.map ConstantSeed.initializer) = some seeded ∧
        ∃ stores, executeDeclarations (packageInputs captured) (freshStores seeded.locals) rows = some stores ∧
          Trace ctx (packageInputs captured) first (freshStores seeded.locals) rows final stores ∧
          (PackagePhysical.runtime captured stores).Fits (PackageBody.context locals)
            (layout file.prefixBytes.length h.signature.info (PackageBody.context locals))
            info.stateSchema (initialFlow (PackageBody.context locals)) := by
  let h := packageHeader file.prefixBytes globals info
  have schema : h.signature.info.stateSchema = info.stateSchema := state_schema_equal header.states
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have within : info.completed < h.signature.info.routines.length := by rw [tables.lengths.2]; exact room
  have member : h.item ∈ h.signature.info.routines := by
    change h.signature.info.routineAt (info.completed + 1) ∈ h.signature.info.routines
    simp only [Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within, Option.getD_some]
    exact List.getElem_mem within
  have modes := readSignature_formal_modes file.prefixBytes globals info true history.declared
  have interfaces := history.interfaces.of_declarations tables.declared tables.routineDeclarations
  have domain : ReaderFrame file.prefixBytes h.frame ∧ h.signature.info.Typed :=
    ⟨packageHeader_frame size history.reader history.typed,
      readSignature_completion_typed size globals history.reader info history.typed⟩
  obtain ⟨known, stored, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room
    {frame := h.frame, reads := []}
  rw [← schema] at known
  obtain ⟨rows, final, sourceRows, _, formed, checked, localState, dischargedRows, shapes, reads, callees, invoke⟩ :=
    PackageSeed.Current.invocation cells specified acceptedSpec specValid specTyped valid length
      (header.states ▸ history.frame.source) history.frame.tables (header.states ▸ history.frame.origins)
      header.window history.separated header.order.bounded rfl header.present domain.1.typed
      (header.cursor ▸ Nat.le_trans started (Nat.le_of_lt header.order.progress)) domain.1.cursor rfl
      (by cases held : h.inAction <;> simp [PackageHeader.catalog])
      (schema ▸ prior.valid) stored domain.2.2.2.2.2.1 known (schema ▸ schemaValid)
      (interfaces.routine_inputs modes member)
      (c := PackageBody.ordinaryCalls file length reader cells base) rfl (current_locals.mp parsed)
  have fields := header_local_frames size header domain.1 started parsed
  refine ⟨rows, final, sourceRows, formed, checked, dischargedRows, shapes, reads, callees, ?_⟩
  intro captured values fits args
  obtain ⟨seeded, _, stores, executed, fitted, trace⟩ :=
    invoke captured values (schema ▸ fits) ((routineInputs_interface modes member) ▸ args)
  refine ⟨seeded, stores, executed, trace, ?_⟩
  rw [← schema]
  exact PackagePhysical.body_entry localState.stored fields.objects.reader.native.ready localState.tables
    (packageInputs_fit (schema ▸ schemaValid) (schema ▸ fits) _ _) fitted false

end Silver.Packages.ProtectedObjects.ActionSource
