module

public import Silver.OutputBodyCertificate
public import Silver.PackageBindingsSpecCertificate
public import Silver.ProtectedSpecificationExtraction
public import Silver.ProtectedPackageSpecificationMeaning
meta import Silver.CertificateWitness

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Native
open Compose PackageBindings ApplicationNative ApplicationPackageDeclarations SpecificationNative
open ApplicationPackageProcedure (ProcedureCalls)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The unique outer package declaration is selected from the certified complete
compiler unit, including its protected branch and ordinary-package fallback. -/
theorem package_actual_source : PackageSource Source.outputBodyTokens := by
  kernel_exact Extraction.package_checked

/-- The Current package retains its full source tree and the export/object
record interfaces required by the public source endpoint. -/
theorem package_actual : PackageChecked Source.outputBodyTokens Source.packageBindingsSpecTokens where
  toPackageSource := package_actual_source
  tree := package_tree
  exportType := by decide +kernel
  objectDefault := by decide +kernel

/-- The extracted original procedure executes the package loop for every input
metadata value, including the partial result of a rejecting declaration. The
nested protected declaration is interpreted by its total reader. -/
theorem original_package_specification (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Control.Backing) (prior : Locals) (text : Source) (info : Metadata) (result : SpecificationResult) :
    Source.lex Source.outputProfileBody = some Source.outputBodyTokens ∧
    PackageSource Source.outputBodyTokens ∧
    (packageBody.Exec (functions (modelSpecificationCalls reader)) (modelProcedures reader other) backing
      (inputLocals prior text info) (fun store => result = projectResult store) ↔
        result = readPackage reader text info) :=
  ⟨Source.outputBodyTokens_correct, package_actual_source, package_body_exec ..⟩

end Silver.Packages.ProtectedObjects.Specification.Native
