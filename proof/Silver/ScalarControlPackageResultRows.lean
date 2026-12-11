module

public import Silver.ScalarControlPackageStart
public import Silver.ApplicationPackageRoutineResults

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageFrameLayout ApplicationPackageFormalStorage ApplicationPackageRoutineResults
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageObjectRows ApplicationPackageRoutineClosedFrames
open ApplicationPackageRoutineSources ExpressionFunctions ExpressionFunctions.PackageNative Initializers

private theorem object_retains_formal {file : OriginalFile} {reader cells state info catalog f}
    (bounded : state.position ≤ file.prefixBytes.length + 1) (prior : FormalPresent state f)
    (inner : ApplicationPackageNames.outerDeclaration info f.bodyName = false)
    (live : (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object.frame.position ≠ 0) :
    FormalPresent (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object.frame f := by
  let next := (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object
  let first := skipAt file.prefixBytes state.position
  let hidden := ApplicationPackageFrames.hideOuter file.prefixBytes state info ⟨first, nameAfter file.prefixBytes first⟩
  obtain ⟨added, kept, _, _⟩ := local_storage bounded live
  have survives := hideOuter_nonouter kept
  have previous : FormalPresent hidden f := by
    constructor
    · intro row selected
      have original := prior.1 row selected
      unfold scalar at selected
      split at selected
      · cases selected; exact survives.1 _ original inner
      · contradiction
    · intro row selected
      have original := prior.2 row selected
      unfold flag at selected
      split at selected
      · cases selected; exact survives.2 _ original inner
      · contradiction
  change FormalPresent next.frame f
  cases kind : next.mark.kind with
  | integer =>
    obtain ⟨_, installed, same⟩ := added.integerStorage kind
    exact ⟨fun row selected => installed ▸ List.mem_append_left _ (previous.1 row selected),
      fun row selected => same ▸ previous.2 row selected⟩
  | boolean =>
    obtain ⟨_, installed, same⟩ := added.booleanStorage kind
    exact ⟨fun row selected => same ▸ previous.1 row selected,
      fun row selected => installed ▸ List.mem_append_left _ (previous.2 row selected)⟩

private theorem locals_retain_formal {file : OriginalFile} {length reader cells base h catalog state last f}
    (size : ValidText file.prefixBytes)
    (walk : LocalsAt (ordinaryCalls file length reader cells base) file.prefixBytes h catalog state last)
    (fields : ObjectFields file.prefixBytes h.signature.info state.frame)
    (earlier : ∀ row ∈ h.signature.info.states, row.name.first < state.frame.position)
    (inner : ApplicationPackageNames.outerDeclaration h.signature.info f.bodyName = false)
    (prior : FormalPresent state.frame f) : FormalPresent last.frame f := by
  induction walk with
  | done => exact prior
  | step state last _ _ moves _ ih =>
    have present := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) moves)
    exact ih (local_object_domain size fields earlier present) (fun row member => Nat.lt_trans (earlier row member) moves)
      (object_retains_formal fields.reader.cursor prior inner present)

/-- After an ordinary completion the actual result rows are precisely the
non-input formals, in signature order. Input-output formals survive local
shadowing; output-only formals are recovered from the native append. -/
theorem procedure_result_rows {file : OriginalFile} {specText constants info globals length reader cells base locals ready}
    (size : ValidText file.prefixBytes) (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready) :
    let h := packageHeader file.prefixBytes globals info
    let formals := h.item.formals h.signature.info
    (∀ formal ∈ formals, ApplicationPackageNames.outerDeclaration h.signature.info formal.bodyName = false) ∧
      ∃ actuals, ProcedureResultsAt (context ready) formals actuals := by
  let h := packageHeader file.prefixBytes globals info
  let s := begun (ordinaryCalls file length reader cells base) file.prefixBytes locals
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have window : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have signedFields := (readSignature_exec file.prefixBytes globals info true).retains_fields
  change SignatureStates.unchangedFields h.signature.info = SignatureStates.unchangedFields info at signedFields
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have exports : h.signature.info.exports = info.exports := by
    simpa only [SignatureStates.unchangedFields] using congrArg Metadata.exports signedFields
  have nonouter : ∀ f ∈ h.item.formals h.signature.info, ApplicationPackageNames.outerDeclaration h.signature.info f.bodyName = false := by
    intro f member
    obtain ⟨i, active, same⟩ := List.mem_map.mp member
    have later := (order.formals.span i (List.mem_range.mp active)).2.1
    change globals.position ≤ (h.signature.info.parameterAt (h.item.formalFirst + i)).bodyName.first at later
    rw [same] at later
    exact name_nonouter (exports ▸ history.exports) (states ▸ history.initial.statesBefore) later
  refine ⟨nonouter, procedure_results_at ?_⟩
  intro f member
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals h.signature.info h.index h.signature.header.position = h.frame := rfl
  obtain ⟨hidden, _, entered⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written present
  have header := routineFrame_source rfl rfl rfl (states ▸ history.initial) window written present
  have fields : ObjectFields file.prefixBytes h.signature.info h.frame :=
    ⟨packageHeader_frame size history.framed history.typed, routineFrame_closed (calls := routineFrameReaders) rfl rfl history.tables present,
      header.source.scalarFields⟩
  let static := CatalogDeclarations.lookup h.catalog (context s).arrayTypes
  obtain ⟨rows, evaluated, source, stored, _, _⟩ := installed_sequence (static := static) (fun _ => rfl) outputs
  have indices : f ∈ (formalIndices h.item).map h.signature.info.parameterAt := by
    simpa only [Routine.formals, formalIndices, List.map_map, Function.comp_def] using member
  have chosenMember (output : Bool) (mode : decide (f.mode = .output) = output) : f ∈ chosen output h.signature.info (formalIndices h.item) := by
    obtain ⟨i, active, equal⟩ := List.mem_map.mp indices
    exact List.mem_flatMap.mpr ⟨i, active, by simp only [ApplicationPackageFormalStorage.selected, equal, mode, ↓reduceIte, List.mem_singleton]⟩
  have final : FormalPresent ready.frame f := by
    by_cases out : f.mode = .output
    · exact stored_formal_present stored (chosenMember true (decide_eq_true out))
    · have headerRow := stored_formal_present entered (chosenMember false (decide_eq_false out))
      have localRow := locals_retain_formal size (enteredLocals_source decls) fields header.source.statesBefore (nonouter f member) headerRow
      have atEnd : FormalPresent evaluated.frame f := by rw [source.fields]; exact localRow
      exact atEnd.stored stored
  exact final.result ⟨ready.frame, false, false⟩ rfl 0

/-- The original writable names read at exit have their declared scalar
values in every fitting body frame, including mutable input-output formals. -/
theorem procedure_outputs_fit {ready : InitializationFrame} {info bound formals actuals}
    (source : ProcedureResultsAt (context ready) formals actuals)
    (localNames : ∀ f ∈ formals, ApplicationPackageNames.outerDeclaration info f.bodyName = false)
    (empty : ready.frame.arrayNames.names = []) (world : ScalarProcedures.World) (s : SharedState)
    (declared : Integer.Fits (context ready).analysis.declared (s.view (layout bound info (context ready))).integers) :
    ArgumentsFit (ScalarProcedures.outputTypes (formals.map Formal.semantic)) ((outputCells formals).map (readCell s.locals)) := by
  rw [← source.evaluates localNames bound world s]
  have scalarRanges : Integer.Fits (ScalarExpression.ranges (context ready).scalarNames)
      (s.view (layout bound info (context ready))).integers := by
    change Integer.Fits (ArrayBindings.viewRanges ready.frame.arrayNames.names [] false
      (ScalarExpression.ranges (ScalarExpression.bodyEnvironment ready.frame.scalarNames))) _ at declared
    rw [empty] at declared
    exact declared
  have one {f actual} (row : FormalResultAt (context ready) f actual) :
      f.domain.Contains (actual.evaluate (scalarState (s.view (layout bound info (context ready))) world)) := by
    cases row with
    | @integer i kind positive active saved =>
      have value := scalarRanges i f.bounds (by rw [ScalarExpression.ranges, ite_eq_left ⟨positive, active⟩, saved])
      rw [Formal.domain, kind]
      change f.bounds.Contains ((s.view (layout bound info (context ready))).integers i)
      exact value
    | boolean kind _ _ _ => simp only [Formal.domain, kind, ScalarFunctions.Actual.evaluate, ScalarType.Contains]
  induction source with
  | nil => trivial
  | @input formal formals actuals mode item ih =>
    simpa only [List.map_cons, Formal.semantic, mode, ScalarProcedures.outputTypes] using
      ih (fun f member => localNames f (List.mem_cons_of_mem _ member))
  | @output f formals actual actuals mode head rest ih =>
    have tail := ih (fun f member => localNames f (List.mem_cons_of_mem _ member))
    cases selected : f.mode with
    | input => exact False.elim (mode selected)
    | output | inputOutput =>
      simpa only [List.map_cons, Formal.semantic, selected, ScalarProcedures.outputTypes, SharedState.actuals,
        evaluateActuals, ArgumentsFit] using And.intro (one head) tail

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
