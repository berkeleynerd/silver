module

public import Silver.ProtectedDeclarationActual
public import Silver.ProtectedPackageSpecificationActual
public import Silver.ProtectedPackageAdmission

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Admission
open Compose PackageBindings ApplicationNative ApplicationPackageDeclarations
open ApplicationPackageProcedure (ProcedureCalls)

/-- The protected declaration callback has the exact original header and body,
and its execution is the callback selected by the enclosing package reader. -/
theorem original_declaration (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Control.Backing) (prior : Locals) (text : Source) (frame : ParserState)
    (info : Metadata) (wanted : SpecificationResult) :
    Source.lex Source.outputProfileBody = some Source.outputBodyTokens ∧
    DeclarationNative.Checked Source.outputBodyTokens ∧
    (DeclarationNative.procedure.Exec (DeclarationNative.functions reader)
      (DeclarationNative.procedures other) backing (DeclarationNative.arguments prior text frame info)
      (fun store => wanted = DeclarationNative.result store) ↔
      wanted = (Native.modelProcedures reader other).protectedSpec text frame info) :=
  ⟨Source.outputBodyTokens_correct, DeclarationNative.actual_source,
    declaration_call reader other backing prior text frame info wanted⟩

/-- On arbitrary admission locals, the package-specification call executes the
checked outer procedure and its checked protected-declaration callback. The
result is written to the original metadata and parser-state locations. -/
theorem original_package_command (reader : BooleanElaboration.Native.Reader)
    (other : ApplicationAdmission.Native.Callees) (procedures : ProcedureCalls)
    (backing : Control.Backing) (prior : Locals)
    (text : Expr ApplicationAdmission.Native.Fn .source)
    (info : ApplicationAdmission.Native.Location .metadata)
    (exports : ApplicationAdmission.Native.Location .state) (next : Locals → ApplicationAdmission.AnalysisResult) :
    Source.lex Source.outputProfileBody = some Source.outputBodyTokens ∧
    DeclarationNative.Checked Source.outputBodyTokens ∧
    Native.PackageSource Source.outputBodyTokens ∧
    (∀ innerPrior source frame metadata wanted,
      DeclarationNative.procedure.Exec (DeclarationNative.functions reader)
        (DeclarationNative.procedures procedures) backing
        (DeclarationNative.arguments innerPrior source frame metadata)
        (fun store => wanted = DeclarationNative.result store) ↔
        wanted = (Native.modelProcedures reader procedures).protectedSpec source frame metadata) ∧
    (let calls := callees reader other
     let source := text.eval calls.function prior
     let metadata := info.expression.eval calls.function prior
     ∃ result : SpecificationResult,
       Native.packageBody.Exec (SpecificationNative.functions (modelSpecificationCalls reader))
         (Native.modelProcedures reader procedures) backing (SpecificationNative.inputLocals prior source metadata)
         (fun store => result = SpecificationNative.projectResult store) ∧
       (ApplicationAdmission.Native.Command.packageSpecification text info exports).eval calls prior next =
         next (exports.set calls (info.set calls prior result.info) result.exports)) :=
  ⟨Source.outputBodyTokens_correct, DeclarationNative.actual_source, Native.package_actual_source,
    declaration_call reader procedures backing,
    package_command reader other procedures backing prior text info exports next⟩

end Silver.Packages.ProtectedObjects.Specification.Admission
