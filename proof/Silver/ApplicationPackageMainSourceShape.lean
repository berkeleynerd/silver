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

theorem checked_meaning {implementation : List String} (source : Checked implementation)
    (calls : PackageMain.Calls) : Meaning implementation calls :=
  ⟨source, PackageMain.eval_result calls⟩

end Silver.ApplicationPackageMain.Native.SourceChecks
