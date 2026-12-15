module

public import Silver.ScalarInitializerPackageMainEquations

@[expose] public section

namespace Silver.ApplicationPackageMain.Native.SourceChecks
open ScalarFunctions.Initializers

/-- The source selector binds the two catalogue-aware calls and all surrounding
commands to the same typed Main body whose evaluation is given below. -/
structure Checked (implementation : List String) : Prop extends PackageMain.Checked implementation where
  tree : PackageMain.checkedTree = true

structure Meaning (implementation : List String) (calls : PackageMain.Calls) : Prop where
  source : Checked implementation
  evaluation : ∀ locals : ApplicationNative.Locals,
    PackageMain.eval calls locals =
      PackageMain.result calls (locals .bundle "sources") (locals .state "exports") (locals .metadata "info")
  acceptedReports : ∀ (info : PackageBindings.Metadata) (declaration : PackageBindings.NameSpan) (frame : Compose.ParserState)
      (loaded : Bool) (out : ApplicationPackages.ApplicationScan) (op : Names.Operation),
    let result := PackageMain.acceptedResult info declaration frame loaded out
    result.mainOwnDirectUses.get op = (frame.directUses.get op || out.completedEffects.directUses.get op) ∧
      (result.mainDirectUses.get op = true ↔ result.mainOwnDirectUses.get op = true ∨
        ∃ item ∈ frame.procedures.items, item.effects.directUses.get op = true) ∧
      result.mainIOLoaded = loaded

theorem checked_meaning {implementation : List String} (source : Checked implementation)
    (calls : PackageMain.Calls) : Meaning implementation calls := by
  refine ⟨source, PackageMain.eval_result calls, ?_⟩
  intro info declaration frame loaded out op
  exact ⟨Names.OperationSet.get_union .., ProcedureBindings.unitUses_member .., rfl⟩

end Silver.ApplicationPackageMain.Native.SourceChecks
