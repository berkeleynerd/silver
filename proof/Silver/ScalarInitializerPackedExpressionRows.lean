module

public import Silver.ScalarInitializerPackedExpressionSite

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ExpressionFunctions.PackageNative ApplicationPackageDeclarations ApplicationPackageRoutineSources

/-- At each selected package expression function, the installed row uses the
physical Function_Result_At at its original opening and actual signature.
The complete-metadata check supplies types and read-only function masks. -/
def Program.PackageExpressionCalls {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (r : PackedReaders) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  ∀ row ∈ p.history.rows, let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
    PackageNative.selected file.prefixBytes h →
    let a := expressionInputs file h
    let f := ActiveFlow.initial h.context.scalarNames (Predicate.initialFacts h.context.hasArguments)
    NativeBody.implementation.eval file.prefixBytes (r.physical.inputCalls file a f) (mark h)
      (fixedAfter file.prefixBytes h.frame.position "(" false) =
      MainPhysical.expression file file.prefixBytes h.context h.frame.position (mark h) h.catalog

theorem Program.packageExpressionCalls {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (r : PackedReaders) : p.PackageExpressionCalls r := by
  intro row member h selected
  let file := OriginalFile.packed sources .packageBody
  let expression := MainPhysical.expression file
  let routines := ControlNative.PackageBody.ordinaryCalls file (bodyLength represented) reader imports.cells imports.ordinary
  let base := mixedUnitCalls reader expression routines
  obtain ⟨index, atRow⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, parsed, advance⟩ := (source_history (base := base) p.history.completions).2 index row atRow
  have ran : run expression routines file.prefixBytes row.before.globals row.before.info = row.result := parsed
  have present : (run expression routines file.prefixBytes row.before.globals row.before.info).globals.position ≠ 0 := by
    rw [ran]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
  obtain ⟨before, _, start⟩ := (p.history.physical_frames p.valid p.specified p.specAccepted p.bodyGuard p.complete).2 row member
  have size := specification_prefix_valid sources p.valid .packageBody
  have eligible := selected_eligible selected present
  obtain ⟨order, _, position, _⟩ := packageHeader_source eligible
  have count := congrArg PackageBindings.Metadata.completed (readSignature_exec file.prefixBytes row.before.globals row.before.info true).retains_fields
  change h.signature.info.completed = row.before.info.completed at count
  have width : h.signature.info.routines.length = row.before.info.routines.length :=
    (readSignature_tables file.prefixBytes row.before.globals row.before.info).lengths.2
  have capacity : h.catalog.library.completed ≤ h.catalog.library.routines.length := by
    change h.signature.info.completed ≤ h.signature.info.routines.length
    rw [count, width]
    exact Nat.le_of_lt eligible.1
  exact physicalExpression (file := file) r h p.valid size (packageHeader_frame size before.framed before.typed)
    (position ▸ Nat.le_trans start (Nat.le_of_lt order.progress)) capacity
    ((p.packedCataloguesTyped.2 row member).2.1) ((public_function_writes p).2 row member)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
