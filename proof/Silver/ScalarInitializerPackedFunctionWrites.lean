module

public import Silver.ScalarInitializerPackedCatalogues
public import Silver.ApplicationPackageSourceFunctionCalls

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies

private theorem completed_writes {base expression routines text before rows result}
    (history : RoutineHistory (unitCalls base expression routines) text before rows result)
    (finalWrites : CompletedFunctionWrites result.info) :
    CompletedFunctionWrites before.info ∧ ∀ row ∈ rows, CompletedFunctionWrites row.before.info := by
  induction history with
  | finished _ _ footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨finalWrites, by simp⟩
  | @added row later result _ _ read advanced _ ih =>
    have source : run expression routines text row.before.globals row.before.info = row.result := read
    have present : (run expression routines text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [source]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    obtain ⟨count, _, _, tables, _⟩ := accepted_tables present
    rw [source] at count tables
    obtain ⟨afterWrites, tail⟩ := ih finalWrites
    have beforeWrites := afterWrites.of_prefix (Nat.le_of_lt (count ▸ Nat.lt_succ_self _))
      (fun index earlier => tables.otherRoutines index (Nat.ne_of_lt earlier))
    exact ⟨beforeWrites, List.forall_mem_cons.mpr ⟨beforeWrites, tail⟩⟩

private theorem signature_writes {text globals info} (before : CompletedFunctionWrites info) :
    CompletedFunctionWrites (packageHeader text globals info).catalog.library := by
  let h := packageHeader text globals info
  have retained := congrArg PackageBindings.Metadata.completed (readSignature_exec text globals info true).retains_fields
  change h.signature.info.completed = info.completed at retained
  have tables := readSignature_tables text globals info
  apply before.of_prefix (Nat.le_of_eq retained)
  intro index earlier
  exact (tables.otherRoutines index (by omega)).symm

/-- The specification's final metadata check applies to the whole bundle.
Every installed function in a preceding package catalogue retains its
original empty write set across later completions and the current signature. -/
theorem public_function_writes {imports reader sources represented ambient answer}
    (p : Initializers.MainPhysical.Application.Program imports reader sources represented ambient answer) :
    CompletedFunctionWrites p.packageResult.info ∧ ∀ row ∈ p.history.rows,
      CompletedFunctionWrites (packageHeader (sources.prefix .packageBody) row.before.globals row.before.info).catalog.library := by
  have finalWrites := completed_function_writes p.complete
  let file := OriginalFile.packed sources .packageBody
  let expression := Initializers.MainPhysical.expression file
  let routines := Mixed.ControlNative.PackageBody.ordinaryCalls file (Initializers.MainPhysical.Application.bodyLength represented)
    reader imports.cells imports.ordinary
  let base := mixedUnitCalls reader expression routines
  have rows := (completed_writes (base := base) p.history.completions finalWrites).2
  exact ⟨finalWrites, fun row member => signature_writes (rows row member)⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
