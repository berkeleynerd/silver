module

public import Silver.ProtectedDeclarationMembers
public import Silver.ProtectedSpecificationDomain
public import Silver.ProtectedPackageSpecificationMeaning
public import Silver.ApplicationAdmissionNative

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Admission
open Compose PackageBindings ApplicationNative ApplicationPackageDeclarations
open ApplicationPackageProcedure (ProcedureCalls)

/-- Select the current package specification at the admission call site. Body,
Main, budget and source-validation callbacks keep their supplied meanings. -/
def callees (reader : BooleanElaboration.Native.Reader) (other : ApplicationAdmission.Native.Callees) :
    ApplicationAdmission.Native.Callees :=
  {other with packageSpecification := readPackage reader}

/-- The nested callback used by the outer package reader is realized by the
complete protected declaration procedure, including both loops and early returns. -/
theorem declaration_call (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Control.Backing) (prior : Locals) (text : Source) (frame : ParserState)
    (info : Metadata) (wanted : SpecificationResult) :
    DeclarationNative.procedure.Exec (DeclarationNative.functions reader)
      (DeclarationNative.procedures other) backing (DeclarationNative.arguments prior text frame info)
      (fun store => wanted = DeclarationNative.result store) ↔
      wanted = (Native.modelProcedures reader other).protectedSpec text frame info :=
  DeclarationNative.procedure_exec reader other backing prior text frame info wanted

/-- The exact in/out result of Package_Spec_At is the result supplied to the
admission wrapper. This holds for arbitrary incoming metadata and local backing. -/
theorem package_call (reader : BooleanElaboration.Native.Reader) (other : ApplicationAdmission.Native.Callees)
    (procedures : ProcedureCalls) (backing : Control.Backing) (prior : Locals)
    (text : Source) (info : Metadata) (wanted : SpecificationResult) :
    Native.packageBody.Exec (SpecificationNative.functions (modelSpecificationCalls reader))
      (Native.modelProcedures reader procedures) backing (SpecificationNative.inputLocals prior text info)
      (fun store => wanted = SpecificationNative.projectResult store) ↔
      wanted = (callees reader other).packageSpecification text info :=
  Native.package_body_exec reader procedures backing prior text info wanted

/-- The enclosing admission command obtains its result from the complete package
procedure, then writes metadata and exports in the original in/out order. All
source and metadata arguments are evaluated before either output is written. -/
theorem package_command (reader : BooleanElaboration.Native.Reader) (other : ApplicationAdmission.Native.Callees)
    (procedures : ProcedureCalls) (backing : Control.Backing) (prior : Locals)
    (text : Expr ApplicationAdmission.Native.Fn .source)
    (info : ApplicationAdmission.Native.Location .metadata)
    (exports : ApplicationAdmission.Native.Location .state) (next : Locals → ApplicationAdmission.AnalysisResult) :
    let calls := callees reader other
    let source := text.eval calls.function prior
    let metadata := info.expression.eval calls.function prior
    ∃ result : SpecificationResult,
      Native.packageBody.Exec (SpecificationNative.functions (modelSpecificationCalls reader))
        (Native.modelProcedures reader procedures) backing (SpecificationNative.inputLocals prior source metadata)
        (fun store => result = SpecificationNative.projectResult store) ∧
      (ApplicationAdmission.Native.Command.packageSpecification text info exports).eval calls prior next =
        next (exports.set calls (info.set calls prior result.info) result.exports) := by
  dsimp only
  refine ⟨readPackage reader _ _, ?_, rfl⟩
  exact (package_call reader other procedures backing prior _ _ _).mpr rfl

theorem declaration_call_valid (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Control.Backing) (prior : Locals) (text : Source) (frame : ParserState)
    (info : Metadata) (valid : ApplicationPackageFrames.stateValid text frame = true) :
    let actual := (Native.modelProcedures reader other).protectedSpec text frame info
    DeclarationNative.procedure.Exec (DeclarationNative.functions reader)
      (DeclarationNative.procedures other) backing (DeclarationNative.arguments prior text frame info)
      (fun store => actual = DeclarationNative.result store) ∧
    actual.info.units = info.units ∧ ApplicationPackageFrames.stateValid text actual.exports = true :=
  ⟨(declaration_call reader other backing prior text frame info _).mpr rfl,
    (read_post reader text frame info).1, read_valid reader text frame info valid⟩

end Silver.Packages.ProtectedObjects.Specification.Admission
