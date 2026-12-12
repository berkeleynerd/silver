module

public import Silver.ScalarControlApplicationFullScan
public import Silver.ProtectedCompletionGetters
public import Silver.ProtectedPackageUnitHistory
public import Silver.ScalarInitializerMainExpression
public import Silver.ScalarInitializerApplicationInputs

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.PackageReaders
open Compose Predicate ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers ExpressionFunctions PackageNative

/-- The reference completion uses the original full recursive application
scanner, retaining both catalogues and every incoming effect field. -/
def body (invocation : OriginalFile) (text : Source) (ctx : ParseContext)
    (before : ApplicationScan) (stop : BodyStop) (required : Bool) (catalog : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let machine := ControlNative.PackageBody.machine file ctx catalog (fun c => CatalogDeclarations.lookup c ctx.arrayTypes)
  ControlNative.Application.fullBody machine ⟨text, ctx, catalog, procedures⟩ before stop required

def ordinary (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) : OrdinaryCalls :=
  {ControlNative.PackageBody.ordinaryCalls file length reader cells base with tail := body file}

def completionCalls (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) : Completion.Calls :=
  Completion.originalGetterCalls file (ordinary file length reader cells base)

def completion (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) : Source → ParserState → PackageBindings.Metadata → CompletionResult :=
  Completion.run (MainPhysical.expression file) (completionCalls file length reader cells base)

def unitCalls (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) : UnitCalls :=
  unitReaders reader (completion file length reader cells base)

/-- Observe the current typed package-unit procedure on the supplied native
backing. Its protected pass and both suffix loops share the same completion. -/
def readUnit (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) (ambient : ApplicationNative.Locals) (text : Source)
    (exports : ParserState) (info : PackageBindings.Metadata) : ApplicationAdmission.BodyResult :=
  PackageUnit.read (unitCalls file length reader cells base)
    (MainPhysical.Application.unitLocals ambient text exports info)

end Silver.Packages.ProtectedObjects.PackageReaders
end
