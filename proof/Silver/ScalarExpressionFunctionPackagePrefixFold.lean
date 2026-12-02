module

public import Silver.ScalarExpressionFunctionPackagePhysicalPrefix
public import Silver.ScalarExpressionFunctionPackageUnitFrames

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies

/-- Fold constructed callable successors in the exact order of the original
package-unit execution. A later row is checked with the prefix built by every
earlier row; no completed routine can be skipped, including an uncalled one. -/
theorem routine_prefix_fold {base expression routines text before rows result}
    (history : RoutineHistory (unitCalls base expression routines) text before rows result)
    (successor : ∀ row ∈ rows, ∀ p library, PrefixFacts row.before.info p library → p.locals = [] →
      ∃ next ordinary, PrefixFacts row.result.info next ordinary ∧ next.locals = [])
    {p : Prefix} {library : RoutineLibrary} (initial : PrefixFacts before.info p library)
    (locals : p.locals = []) :
    ∃ final ordinary, PrefixFacts result.info final ordinary ∧ final.locals = [] := by
  induction history generalizing p library with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨p, library, initial, locals⟩
  | @added row later result phase pending read advanced rest ih =>
    obtain ⟨next, ordinary, valid, empty⟩ := successor row (by simp) p library initial locals
    exact ih (fun item member => successor item (List.mem_cons_of_mem _ member)) valid empty

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
