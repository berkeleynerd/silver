module

public import Silver.ProtectedMainStatements
public import Silver.ScalarWorkerMainCalls
public import Silver.ScalarWorkerApplicationFullScanner

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages
open ConditionNative.Reached

/-- The actual public worker and the complete source scanner return the
same full result at every reached Main frame, including rejected bodies. -/
theorem StatementFrame.fullWorkerScan {file start info} (frame : StatementFrame file start info)
    (physical : PhysicalLibrary) (valid : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (complete : info.completed ≤ info.routines.length)
    (writes : ApplicationPackageDeclarations.CompletedFunctionWrites info) :
    WorkerScanner.mainScan physical.toPhysicalWorkers file .application start info = fullMainScan file start info := by
  let scope := statementScope file start info
  let tables := fun catalog => CatalogDeclarations.lookup catalog scope.ctx.arrayTypes
  let machine := statementMachine file (Adapter.contextOf start) tables
  let site : ControlNative.Application.Invocation := ⟨.tail .endOnly true, scope, applicationOf (bodyOf start)⟩
  have entry := frame.fullEntry physical valid legal complete writes tables (fun _ => rfl)
  have same := WorkerScanner.ApplicationScanReader.full_read_equal physical machine site (fun _ => rfl) entry
  unfold WorkerScanner.mainScan WorkerScanner.statementTail fullMainScan fullStatementTail
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  exact same

end Silver.ScalarFunctions.Initializers.MainPhysical
