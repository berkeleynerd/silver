module

public import Silver.ScalarControlPackageReachedFrame
public import Silver.ScalarInitializerPackageBodyEntry

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ApplicationPackageBodies ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames
open ApplicationPackageFormalStorage ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

/-- Bind the actual inputs and specification constants, then execute the
original local declarations up to the output assignments. The same checked
declarations serve every invocation of either kind of ordinary routine. -/
theorem invocation_locals {file : OriginalFile} {length reader cells base globals info locals}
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
    (parsed : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals) :
    let h := packageHeader file.prefixBytes globals info
    let inputs := routineInputs h.signature.info h.item
    let seeds := specificationSeeds specRows
    let ctx := PackageSeed.context h.signature.info specText.length specEnd.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame inputs seeds
    ∃ rows final,
      PackagePhysical.LocalDeclarations file file.prefixBytes.length (ordinaryCalls file length reader cells base) h h.catalog env.functions ctx
        {frame := h.frame} first rows locals ∧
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
          (PackagePhysical.runtime captured stores).Fits (context locals)
            (layout file.prefixBytes.length h.signature.info (context locals)) info.stateSchema (initialFlow (context locals)) := by
  let h := packageHeader file.prefixBytes globals info
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have window : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  obtain ⟨_, retained, added⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written present
  have cursor : h.frame.position = h.signature.header.position := added.position.trans retained.position
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have schema : h.signature.info.stateSchema = info.stateSchema := state_schema_equal states
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have within : info.completed < h.signature.info.routines.length := by rw [tables.lengths.2]; exact room
  have member : h.item ∈ h.signature.info.routines := by
    change h.signature.info.routineAt (info.completed + 1) ∈ h.signature.info.routines
    simp only [PackageBindings.Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within, Option.getD_some]
    exact List.getElem_mem within
  have modes := readSignature_formal_modes file.prefixBytes globals info true history.declared
  have interfaces := history.interfaces.of_declarations tables.declared tables.routineDeclarations
  have header := packageHeader_frame size history.framed history.typed
  obtain ⟨known, stored, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room {frame := h.frame, reads := []}
  rw [← schema] at known
  have capacity := (readSignature_completion_typed size globals history.framed info history.typed).2.2.2.2.1
  obtain ⟨rows, final, sourceRows, _, formed, checked, localState, dischargedRows, shapes, reads, callees, invoke⟩ :=
    PackageSeed.invocation cells specified specOrder specEmpty specValid specFrame valid length
      (states ▸ history.initial) history.tables (states ▸ history.origin) window history.separated order.bounded written present
      header.typed (cursor ▸ Nat.le_trans started (Nat.le_of_lt order.progress)) header.cursor rfl
      (by cases held : h.inAction <;> simp [PackageHeader.catalog])
      (schema ▸ prior.valid) stored capacity known (schema ▸ schemaValid) (interfaces.routine_inputs modes member)
      (c := ordinaryCalls file length reader cells base) rfl parsed
  obtain ⟨fields, _, _, _⟩ := local_fields size history started signed present parsed
  refine ⟨rows, final, sourceRows, formed, checked, dischargedRows, shapes, reads, callees, ?_⟩
  intro captured values fits args
  obtain ⟨seeded, _, stores, executed, fitted, trace⟩ :=
    invoke captured values (schema ▸ fits) ((routineInputs_interface modes member) ▸ args)
  refine ⟨seeded, stores, executed, trace, ?_⟩
  rw [← schema]
  exact PackagePhysical.body_entry localState.stored fields.reader.native.ready localState.tables
    (packageInputs_fit (schema ▸ schemaValid) (schema ▸ fits) _ _) fitted false

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
