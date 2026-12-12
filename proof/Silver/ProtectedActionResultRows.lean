module

public import Silver.ProtectedActionLocalInvocation
public import Silver.ScalarControlPackageResultRows

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageFormalStorage
open ApplicationPackageRoutineResults ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Source-defined formal addresses remain local to the protected routine.
The actual local declarations retain input-output rows and the second output
pass installs output-only rows, in the original signature order. -/
theorem result_rows {file : OriginalFile} {length reader cells base globals info locals ready}
    {specText constants}
    (size : ValidText file.prefixBytes)
    (history : RoutineSources specText constants file.prefixBytes globals info)
    (header : HeaderSource file.prefixBytes globals info)
    (locked : (packageHeader file.prefixBytes globals info).inAction = true)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
        file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info
      let calls := PackageReaders.completionCalls file length reader cells base
      Completion.installOutputs calls file.prefixBytes h h.catalog
        (begun calls.ordinary file.prefixBytes locals) = some ready) :
    let h := packageHeader file.prefixBytes globals info
    let formals := h.item.formals h.signature.info
    (∀ formal ∈ formals, ApplicationPackageNames.outerDeclaration h.signature.info formal.bodyName = false) ∧
      ∃ actuals, ProcedureResultsAt (PackageBody.context ready) formals actuals := by
  let h := packageHeader file.prefixBytes globals info
  let c := PackageBody.ordinaryCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  have signedFields := (readSignature_exec file.prefixBytes globals info true).retains_fields
  change SignatureStates.unchangedFields h.signature.info = SignatureStates.unchangedFields info at signedFields
  have exports : h.signature.info.exports = info.exports := by
    simpa only [SignatureStates.unchangedFields] using congrArg Metadata.exports signedFields
  have nonouter : ∀ f ∈ h.item.formals h.signature.info,
      ApplicationPackageNames.outerDeclaration h.signature.info f.bodyName = false := by
    intro f member
    obtain ⟨i, active, same⟩ := List.mem_map.mp member
    have later := (header.order.formals.span i (List.mem_range.mp active)).2.1
    change globals.position ≤ (h.signature.info.parameterAt (h.item.formalFirst + i)).bodyName.first at later
    rw [same] at later
    exact name_nonouter (exports ▸ history.exports) (header.states ▸ history.frame.source.statesBefore) later
  refine ⟨nonouter, procedure_results_at ?_⟩
  intro f member
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  obtain ⟨_, _, entered⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written header.present
  have fields : ObjectFields file.prefixBytes h.signature.info h.frame :=
    ⟨packageHeader_frame size history.reader history.typed, header.closed, header.frame.source.scalarFields⟩
  let static := CatalogDeclarations.lookup h.catalog (PackageBody.context s).arrayTypes
  dsimp only at outputs
  rw [current_outputs _ _ _ _ _ _ _ _ locked] at outputs
  obtain ⟨rows, evaluated, sequence, stored, _, _⟩ := installed_sequence (static := static) (fun _ => rfl) outputs
  have indices : f ∈ (formalIndices h.item).map h.signature.info.parameterAt := by
    simpa only [Routine.formals, formalIndices, List.map_map, Function.comp_def] using member
  have chosenMember (output : Bool) (mode : decide (f.mode = .output) = output) :
      f ∈ chosen output h.signature.info (formalIndices h.item) := by
    obtain ⟨i, active, equal⟩ := List.mem_map.mp indices
    exact List.mem_flatMap.mpr ⟨i, active, by
      simp only [ApplicationPackageFormalStorage.selected, equal, mode, ↓reduceIte, List.mem_singleton]⟩
  have final : FormalPresent ready.frame f := by
    by_cases out : f.mode = .output
    · exact stored_formal_present stored (chosenMember true (decide_eq_true out))
    · have headerRow := stored_formal_present entered (chosenMember false (decide_eq_false out))
      have localRow := PackageBody.locals_retain_formal size (enteredLocals_source (current_locals.mp decls))
        fields header.frame.source.statesBefore (nonouter f member) headerRow
      have atEnd : FormalPresent evaluated.frame f := by rw [sequence.fields]; exact localRow
      exact atEnd.stored stored
  exact final.result ⟨ready.frame, false, false⟩ rfl 0

end Silver.Packages.ProtectedObjects.ActionSource
