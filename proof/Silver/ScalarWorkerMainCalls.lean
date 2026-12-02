module

public import Silver.ScalarWorkerApplicationScanner
public import Silver.ScalarWorkerOrdinaryScanner
public import Silver.ScalarInitializerMainStatements

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached ApplicationPackages

/-- The single-file and packed callers share the complete native context but
dispatch to their respective source routines. -/
noncomputable def statementTail (w : PhysicalWorkers) (kind : BodyKind) (invocation : OriginalFile)
    (root : Predicate.Native.Context) (text : Source) (c : ParseContext) (input : ApplicationScan)
    (stop : BodyStop) (required : Bool) (catalog : Visibility.Catalog) (procedures : ProcedureBindings.Metadata) :=
  let file := CatalogOperands.fileAt invocation text
  let p := statementMachine file root (fun cat => CatalogDeclarations.lookup cat c.arrayTypes)
  let scope : ControlNative.Ordinary.Scope := ⟨text, c, catalog, procedures⟩
  match kind with
  | .ordinary => OrdinaryScan.read w p ⟨.bodyCall stop required, scope, input⟩
  | .application => ApplicationScanReader.read w p ⟨.tail stop required, scope, input⟩

noncomputable def mainScan (w : PhysicalWorkers) (file : OriginalFile) (kind : BodyKind) (start : ScanResult)
    (info : PackageBindings.Metadata) :=
  statementTail w kind file (Adapter.contextOf start) file.prefixBytes (contextOf start) (applicationOf (bodyOf start))
    .endOnly true (mainCatalog start.state info) start.state.procedures

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
