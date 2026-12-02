module

public import Silver.ScalarExpressionFunctionPackageNativeHistory

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies

/-- Neither successful completion arm changes the enclosing unit spans or
exports. The matching signature may update its own routine and formal row. -/
theorem accepted_outer_metadata {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    let out := run expression calls text globals info
    out.info.units = info.units ∧ out.info.exports = info.exports := by
  obtain ⟨_, _, _, _, arm, _, result⟩ := accepted_arm present
  have retained := (readSignature_exec text globals info true).retains_fields
  rw [result]
  constructor
  · simpa only [ArmResult.install, finishedInfo, packageHeader, SignatureStates.unchangedFields]
      using congrArg PackageBindings.Metadata.units retained
  · simpa only [ArmResult.install, finishedInfo, packageHeader, SignatureStates.unchangedFields]
      using congrArg PackageBindings.Metadata.exports retained

/-- Carry the actual specification's identity and exported rows through every
ordinary or expression completion in the native package-unit history. -/
theorem source_outer_metadata {base expression routines text before rows result}
    (history : RoutineHistory (unitCalls base expression routines) text before rows result) :
    result.info.units = before.info.units ∧ result.info.exports = before.info.exports := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨rfl, rfl⟩
  | @added row later result phase pending read advanced rest ih =>
    have source : run expression routines text row.before.globals row.before.info = row.result := read
    have present : (run expression routines text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [source]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    have kept := accepted_outer_metadata present
    rw [source] at kept
    exact ⟨ih.1.trans kept.1, ih.2.trans kept.2⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
