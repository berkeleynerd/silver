module

public import Silver.ProtectedPackageSpecificationNative
public import Silver.ApplicationPackageBodiesSourceShape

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

end Silver.Packages.ProtectedObjects.Specification.Native
