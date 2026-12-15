module

public import Silver.ProtectedPackageSpecificationNative
public import Silver.ApplicationPackageBodiesSourceShape
public import Silver.ApplicationPackageDeclarationsObjectSourceRequirements
public import Silver.ApplicationPackageExportSourceShape

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Native
open SourceBridge ApplicationPackageDeclarations

/-- Both comparisons select the unique declaration in the supplied token
stream. The complete body includes the sections common to ordinary packages. -/
structure PackageSource (tokens : List String) : Prop where
  header : procedureHeader "package_spec_at" "is" tokens = some (expectedTokens
    "(Text : String; Info : in out Packages.Metadata; Exports : out Parser_State) with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length, Post => Info.Units = Info.Units'Old and then Valid_State (Text, Exports)")
  body : ApplicationPackageBodies.SourceChecks.ordinaryProcedure "package_spec_at" tokens =
    some (packageBody.render SpecificationNative.functionNames)

/-- The Current tree retains all three structural checks used by the
specification interpreter, including its new protected-declaration arm. -/
structure PackageTree : Prop where
  formed : packageBody.wellFormed SpecificationNative.functionNames = true
  bodyScopes : packageBody.scoped SpecificationNative.scope ["info", "exports"] = true
  named : packageBody.namedCorrect (fun _ => []) = true

/-- Complete specification source and record interfaces for the one current
package reader. The export record and object-default gate remain explicit. -/
structure PackageChecked (profile packages : List String) : Prop extends PackageSource profile where
  tree : PackageTree
  exportType : Silver.Lexical.SourceBridge.recordDeclaration "export_declaration" packages =
    some ReaderSourceChecks.exportItemRecord
  objectDefault : functionHeader "package_object_at" "is" profile = some ObjectSourceChecks.objectHeader

end Silver.Packages.ProtectedObjects.Specification.Native
