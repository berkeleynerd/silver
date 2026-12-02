module

public import Silver.ScalarInitializerApplicationProgram
public import Silver.ApplicationPackageCurrentBodiesSource
public import Silver.ApplicationPackageMainSourceChecks

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence

/-- The same selected Package_Main_At tree runs the package declaration and
statement helpers installed for this actual packed file. -/
theorem original_main_call (imports : Imports)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) :
    ApplicationPackageMain.Native.SourceChecks.Meaning Source.outputBodyTokens (packedCalls imports.main sources exports info) :=
  ApplicationPackageMain.Native.SourceChecks.actual_meaning _

/-- Package_Body_At reads its formal text, exports and metadata, and the value
observed from this execution is the exact result used by the outer wrapper. -/
theorem original_unit_call (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (ambient : ApplicationNative.Locals)
    (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) :
    let calls := imports.unit reader file length
    let locals := unitLocals ambient text exports info
    ApplicationPackageBodies.SourceChecks.ordinaryProcedure "package_body_at" Source.outputBodyTokens =
      some (ApplicationPackageUnit.Native.body.render ApplicationPackageUnit.Native.functionNames) ∧
      ∃ out, ApplicationPackageUnit.Native.body.eval (ApplicationPackageUnit.Native.modelFunctions calls)
        (ApplicationPackageUnit.Native.modelProcedures calls) ((locals .source "text").length + 2) locals = some out ∧
        ApplicationPackageUnit.Native.observed out = imports.readUnit reader file length ambient text exports info :=
  ⟨ApplicationPackageBodies.SourceChecks.Current.actual_checked.unitBody, _, (unit_total imports reader file length (unitLocals ambient text exports info)).choose_spec, rfl⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
