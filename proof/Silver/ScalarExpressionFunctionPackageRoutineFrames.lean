module

public import Silver.ScalarExpressionFunctionPackageRoutineHistory
public import Silver.ScalarExpressionFunctionPackageUnitHistory
public import Silver.ScalarControlPackageReachedFrame

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineSources

/-- Fold the two physical completion arms in their original source order.
Every intermediate frame and the final metadata representation are recovered
from the initial declaration history; no completed routine semantics or final
metadata typing is assumed. -/
theorem routine_source_frames {file : OriginalFile} {specText constants base length reader cells primitives before rows result}
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineHistory
      (unitCalls base (Initializers.MainPhysical.expression file)
        (Mixed.ControlNative.PackageBody.ordinaryCalls file length reader cells primitives))
      file.prefixBytes before rows result)
    (known : RoutineFrameFacts specText constants file.prefixBytes before.globals before.info)
    (started : file.first ≤ before.globals.position) :
    result.info.Typed ∧ ∀ row ∈ rows,
      RoutineFrameFacts specText constants file.prefixBytes row.before.globals row.before.info ∧
      RoutineFrameFacts specText constants file.prefixBytes row.result.globals row.result.info ∧
      file.first ≤ row.before.globals.position := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨known.typed, by simp⟩
  | @added row later result phase pending read advanced rest ih =>
    have actual : run (Initializers.MainPhysical.expression file)
        (Mixed.ControlNative.PackageBody.ordinaryCalls file length reader cells primitives)
        file.prefixBytes row.before.globals row.before.info = row.result := read
    have present : (run (Initializers.MainPhysical.expression file)
        (Mixed.ControlNative.PackageBody.ordinaryCalls file length reader cells primitives)
        file.prefixBytes row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [actual]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    have next : RoutineFrameFacts specText constants file.prefixBytes row.result.globals row.result.info := by
      by_cases chosen : selected file.prefixBytes (packageHeader file.prefixBytes row.before.globals row.before.info)
      · exact actual ▸ expression_native_history size known chosen present
      · exact actual ▸ Mixed.ControlNative.PackageBody.ordinary_source_history valid size known started chosen present
    have tail := ih next (Nat.le_trans started (Nat.le_of_lt advanced))
    refine ⟨tail.1, ?_⟩
    intro seen member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨known, next, started⟩
    · exact tail.2 seen later

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
