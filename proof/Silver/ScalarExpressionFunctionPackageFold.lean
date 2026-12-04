module

public import Silver.ScalarExpressionFunctionPackageNativeHistory

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies

/-- The package boundary fields retained by either successful completion arm. -/
structure OuterFields (before after : PackageBindings.Metadata) : Prop where
  units : after.units = before.units
  exports : after.exports = before.exports
  ioLoaded : after.ioLoaded = before.ioLoaded

theorem accepted_outer_fields {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    OuterFields info (run expression calls text globals info).info := by
  obtain ⟨_, _, _, _, arm, _, result⟩ := accepted_arm present
  have retained := (readSignature_exec text globals info true).retains_fields
  rw [result]
  constructor
  · simpa only [ArmResult.install, finishedInfo, packageHeader, SignatureStates.unchangedFields]
      using congrArg PackageBindings.Metadata.units retained
  · simpa only [ArmResult.install, finishedInfo, packageHeader, SignatureStates.unchangedFields]
      using congrArg PackageBindings.Metadata.exports retained
  · simpa only [ArmResult.install, finishedInfo, packageHeader, SignatureStates.unchangedFields]
      using congrArg PackageBindings.Metadata.ioLoaded retained

theorem accepted_outer_metadata {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    let out := run expression calls text globals info
    out.info.units = info.units ∧ out.info.exports = info.exports := by
  have retained := accepted_outer_fields present
  exact ⟨retained.units, retained.exports⟩

/-- Carry the enclosing spans, exported rows and the body context's I/O flag
through all ordinary and expression completions of the original unit loop. -/
theorem source_outer_fields {base expression routines text before rows result}
    (history : RoutineHistory (unitCalls base expression routines) text before rows result) :
    OuterFields before.info result.info := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨rfl, rfl, rfl⟩
  | @added row later result phase pending read advanced rest ih =>
    have source : run expression routines text row.before.globals row.before.info = row.result := read
    have present : (run expression routines text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [source]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    have kept := accepted_outer_fields present
    rw [source] at kept
    exact ⟨ih.units.trans kept.units, ih.exports.trans kept.exports, ih.ioLoaded.trans kept.ioLoaded⟩

theorem source_outer_metadata {base expression routines text before rows result}
    (history : RoutineHistory (unitCalls base expression routines) text before rows result) :
    result.info.units = before.info.units ∧ result.info.exports = before.info.exports := by
  have retained := source_outer_fields history
  exact ⟨retained.units, retained.exports⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
