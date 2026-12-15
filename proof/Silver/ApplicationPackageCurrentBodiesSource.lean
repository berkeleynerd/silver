module

public import Silver.ProtectedCompletionActual
public import Silver.ProtectedPackageUnitSourceChecks
public import Silver.ScalarInitializerPackageGlobalSourceChecks
public import Silver.NamesSourceBridge

@[expose] public section

namespace Silver.ApplicationPackageBodies.SourceChecks.Current
open SourceBridge
open ScalarFunctions.ExpressionFunctions ScalarFunctions.Initializers
open Packages.ProtectedObjects

/-- The complete protected and ordinary unit paths share the original context,
object and completion implementations. Both native unit tree checks and all
nested protected-body/state-declaration source gates remain explicit. -/
structure Checked (tokens : List String) : Prop where
  completion : Completion.Native.Checked tokens
  contextReader : Names.SourceBridge.CheckedSource
  contextCall : ∀ reader completion names, Names.InterpretedSource names →
    ∀ text, Names.ValidText text → ∀ first, Names.ValidContext text first 0 0 →
      ApplicationPackageUnit.Native.modelFunctions (unitReaders reader completion) _ .readContext text first =
        names.readContext text first 0 0
  unitTree : ApplicationPackageUnit.Native.currentBody.wellFormed ApplicationPackageUnit.Native.functionNames = true ∧
    ApplicationPackageUnit.Native.currentBody.scoped
      [(.source, "text"), (.state, "exports"), (.metadata, "info"), (.truth, "accepted")]
      ["info", "accepted"] = true ∧
    ApplicationPackageUnit.Native.currentBody.namedCorrect (fun _ => []) = true
  unitHeader : procedureHeader "package_body_at" "is" tokens = some SourceChecks.unitHeader
  unitBody : ordinaryProcedure "package_body_at" tokens =
    some (ApplicationPackageUnit.Native.currentBody.render ApplicationPackageUnit.Native.functionNames)
  protectedBody : BodyFrame.Native.Checked tokens
  stateRow : StateDeclarationSource.Checked tokens
  object : PackageObjectNative.Checked tokens

theorem actual_checked : Checked Source.outputBodyTokens where
  completion := Completion.Native.actual_checked
  contextReader := Names.SourceBridge.checked_source
  contextCall _ _ names source text valid first context :=
    (Names.interpreted_read names source text valid first 0 0 context).symm
  unitTree := ApplicationPackageUnit.Native.current_tree
  unitHeader := PackageUnit.actual_checked.header
  unitBody := PackageUnit.actual_checked.code
  protectedBody := PackageUnit.actual_checked.protectedBody
  stateRow := PackageUnit.actual_checked.stateRow
  object := ApplicationPackageDeclarations.ObjectSourceChecks.actual_checked.object

end Silver.ApplicationPackageBodies.SourceChecks.Current
