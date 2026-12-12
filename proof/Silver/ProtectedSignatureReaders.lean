module

public import Silver.ProtectedSignatureNative
public import Silver.ApplicationPackageNameReaders

@[expose] public section

namespace Silver.ApplicationPackageDeclarations.SignatureNative.Current
open Compose ApplicationNative Control ApplicationPackageProcedure
open ApplicationPackageNames

/-- Evaluate the same source-selected Package_Name_Fresh tree with its actual
fourth formal. Ordinary and protected declarations share the imported tree. -/
def freshName (calls : ApplicationPackageNames.Native.Calls) : Fresh :=
  fun source info name member => ApplicationPackageNames.Native.nameFreshBody.eval calls.get
    ({text := source, info, name, protectedMember := member} : ApplicationPackageNames.Native.Inputs).locals

theorem freshName_false (calls : ApplicationPackageNames.Native.Calls) (source : Source)
    (info : PackageBindings.Metadata) (name : PackageBindings.NameSpan) :
    freshName calls source info name false = ApplicationPackageNames.Native.freshName calls source info name := rfl

theorem freshName_meaning (calls : ApplicationPackageNames.Native.Calls)
    (primitives : ApplicationPackageNames.Native.PrimitiveMeaning calls)
    (source : Source) (info : PackageBindings.Metadata) (name : PackageBindings.NameSpan) (member : Bool) :
    freshName calls source info name member = scopedNameFresh source info name member :=
  (ApplicationPackageNames.Native.fresh_denotation calls source info name member).trans
    (ApplicationPackageNames.Native.fresh_meaning calls primitives source info name member)

/-- The default ordinary invocation executes the current body, including the
explicit scope argument, on every metadata value and original scratch store. -/
theorem ordinary_reader_exec (assertions : Calls) (procedures : ProcedureCalls) (backing : Backing)
    (prior : Locals) (source : Source) (outer : ParserState) (info : PackageBindings.Metadata)
    (completing : Bool) (result : SignatureResult) :
    body.Exec (functions {assertions with base := modelSignatureCalls} scopedNameFresh)
      {procedures with appendFormal := appendFormal} backing
      (inputLocals prior source outer info completing false) (fun store => result = projectResult store) ↔
      result = readSignature source outer info completing := by
  rw [exec_iff]
  change SignatureExec modelSignatureCalls source outer info completing result ↔ _
  exact ⟨fun run => run.unique (readSignature_exec source outer info completing),
    fun same => same ▸ readSignature_exec source outer info completing⟩

/-- The protected declaration invokes that same current body with the True
scope flag. Its complete two-output record includes all rejecting partial writes. -/
theorem member_reader_exec (assertions : Calls) (procedures : ProcedureCalls) (backing : Backing)
    (prior : Locals) (source : Source) (outer : ParserState) (info : PackageBindings.Metadata)
    (result : SignatureResult) :
    body.Exec (functions {assertions with base := modelSignatureCalls} scopedNameFresh)
      {procedures with appendFormal := appendFormal} backing
      (inputLocals prior source outer info false true) (fun store => result = projectResult store) ↔
      result = Packages.ProtectedObjects.Specification.readMemberSignature source outer info := by
  rw [exec_iff]
  change SignatureExec Packages.ProtectedObjects.Specification.protectedSignatureCalls source outer info false result ↔ _
  exact ⟨fun run => run.unique (Packages.ProtectedObjects.Specification.readMemberSignature_exec source outer info),
    fun same => same ▸ Packages.ProtectedObjects.Specification.readMemberSignature_exec source outer info⟩

end Silver.ApplicationPackageDeclarations.SignatureNative.Current
