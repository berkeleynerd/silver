module

public import Silver.ScalarWorkerMainScanner
public import Silver.ScalarInitializerSingleSyntax

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached
open ApplicationPackages SourceBridge WorkerScanner

/-- Render the complete Read_Statements adapter around its actual call tree.
Main_Catalog is applied to the same parser state which supplies Procedures. -/
def singleAdapterTokens (call : Single.BodyCall) : List String :=
  ["context", ":", "constant", "body_context", ":="] ++ Adapter.adapterFunction.context.render ++
  [";", "result", ":", "constant", "body_scan", "(", "scan", ".", "state", ".", "scalar_names", ".", "count", ")", ":="] ++
  call.render ++ [";", "begin", "return"] ++ Adapter.adapterFunction.returned.render ++ [";", "end", "read_statements", ";"]

def singleAdapterEval (w : PhysicalWorkers) (call : Single.BodyCall)
    (text : Source) (scan : ScanResult) (token : ShellToken) : ScanResult :=
  let frame : Adapter.Frame := {text, scan, token}
  let entered := {frame with context := Adapter.adapterFunction.context.eval BodyNative.modelCalls frame}
  let root := call.context.eval BodyNative.modelCalls entered
  let before := call.before.eval BodyNative.modelCalls entered
  let stop := call.stop.eval BodyNative.modelCalls entered
  let catalog := mainCatalog (call.catalogState.eval BodyNative.modelCalls entered) {}
  let procedures := call.procedures.eval BodyNative.modelCalls entered
  let result := (WorkerScanner.statementTail w .ordinary (.single text) root text root.model
    (applicationOf before) stop true catalog procedures).scan
  Adapter.adapterFunction.returned.eval BodyNative.modelCalls {entered with result}

structure SingleAdapterInterpretation (tokens : List String) (w : PhysicalWorkers) : Prop where
  source : Single.Checked tokens
  statements :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_statements" tokens =
      some (singleAdapterTokens Single.bodyCall) ∧
    ∀ text scan token, readStatements w text scan token = singleAdapterEval w Single.bodyCall text scan token

theorem single_adapter_interpreted {tokens} (source : Single.Checked tokens) (w : PhysicalWorkers) :
    SingleAdapterInterpretation tokens w where
  source := source
  statements := ⟨source.statements, fun _ _ _ => rfl⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource

end
