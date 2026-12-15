module

public import Silver.ApplicationPackageSourceBridge
public import Silver.ApplicationAdmissionSourceChecks
public import Silver.ApplicationAdmissionChargeSourceChecks
public import Silver.ApplicationPackageDeclarationsSourceChecks
public import Silver.ProtectedPackageAdmissionActual
public import Silver.ApplicationPackageBodiesSourceChecks
public import Silver.ApplicationPackageMainSourceChecks
public import Silver.ApplicationPackageNamesSourceChecks
public import Silver.ApplicationPackageSpellingSourceChecks
public import Silver.ApplicationPackageSupportSourceChecks
public import Silver.ApplicationPackageCallSourceChecks
public import Silver.ApplicationPackageImportSourceChecks
public import Silver.ApplicationPackageStatementSourceChecks
public import Silver.StaticBooleanActualSource
public import Silver.ApplicationUnitsSourceBridge
public import Silver.OutputSourceBridge

@[expose] public section

/-! The current package admission, declarations, completions, statements and calls
are checked against one certified Output_Profile token stream. -/
namespace Silver.ApplicationPackageSourceBridge.Actual
open Compose Compose.Expressions ApplicationPackageDeclarations

export Packages.ProtectedObjects.Specification.Admission (original_package_command)

theorem shared_checked : SharedChecks Source.outputSpecTokens Source.outputBodyTokens
    Source.scalarExpressionSpecTokens Source.packageBindingsSpecTokens where
  admission := ApplicationAdmission.Native.SourceChecks.actual_checked
  object := ObjectSourceChecks.actual_checked
  signature := ReaderSourceChecks.signature_actual_checked
  append := ReaderSourceChecks.append_actual_checked
  specification := ReaderSourceChecks.specification_actual_checked

structure CheckedSource : Prop where
  specification : Source.lex Source.outputProfileSpec = some Source.outputSpecTokens
  implementation : Source.lex Source.outputProfileBody = some Source.outputBodyTokens
  scalars : Source.lex Source.scalarExpressionSpec = some Source.scalarExpressionSpecTokens
  packages : Source.lex Source.packageBindingsSpec = some Source.packageBindingsSpecTokens
  core : SharedChecks Source.outputSpecTokens Source.outputBodyTokens
    Source.scalarExpressionSpecTokens Source.packageBindingsSpecTokens
  protectedDeclaration : Packages.ProtectedObjects.Specification.DeclarationNative.Checked Source.outputBodyTokens
  bodies : ApplicationPackageBodies.SourceChecks.CheckedSource
  main : ApplicationPackageMain.Native.SourceChecks.Checked Source.outputBodyTokens
  charge : ApplicationAdmission.Charge.SourceChecks.Checked Source.outputBodyTokens
  units : ApplicationUnits.SourceBridge.CheckedSource
  output : Output.SourceBridge.CheckedSource
  names : ApplicationPackageNames.SourceChecks.CheckedSource
  spelling : ApplicationPackageSpelling.SourceChecks.CheckedSource
  support : ApplicationPackageSupport.SourceChecks.CheckedSource
  imports : ApplicationPackageImport.SourceChecks.CheckedSource
  statements : ApplicationPackageBodies.OriginalStatements.CheckedSource
  calls : ApplicationPackageCalls.CheckedSource
  boolean : BooleanElaboration.Native.SourceChecks.Checked Source.outputBodyTokens
  booleanInitializer : ScalarFunctions.Initializers.NativeArrayReads.Checked Source.outputBodyTokens

theorem checked_source : CheckedSource where
  specification := Source.outputSpecTokens_correct
  implementation := Source.outputBodyTokens_correct
  scalars := Source.scalarExpressionSpecTokens_correct
  packages := Source.packageBindingsSpecTokens_correct
  core := shared_checked
  protectedDeclaration := Packages.ProtectedObjects.Specification.DeclarationNative.actual_source
  bodies := ApplicationPackageBodies.SourceChecks.checked_source
  main := ApplicationPackageMain.Native.SourceChecks.actual_checked
  charge := ApplicationAdmission.Charge.SourceChecks.actual_checked
  units := ApplicationUnits.SourceBridge.checked_source
  output := Output.SourceBridge.checked_source
  names := ApplicationPackageNames.SourceChecks.checked_source
  spelling := ApplicationPackageSpelling.SourceChecks.checked_source
  support := ApplicationPackageSupport.SourceChecks.checked_source
  imports := ApplicationPackageImport.SourceChecks.checked_source
  statements := ApplicationPackageBodies.OriginalStatements.checked_source
  calls := ApplicationPackageCalls.checked_source
  boolean := BooleanElaboration.Native.SourceChecks.actual_checked
  booleanInitializer := BooleanInitializer.actual_checked

end Silver.ApplicationPackageSourceBridge.Actual
