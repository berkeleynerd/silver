module

public import Silver.ScalarWorkerPackageCompletionReader
public import Silver.ScalarExpressionNativeEquations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarExpression.Native ArrayBindings.InitializerCells

/-- The nonlocal Integer arm passes the declaring name, and uses the native
defaults for the entire array store, caller, flow, role, sign and read mode. -/
def integer (w : PhysicalWorkers) (text : Source) (p : Nat) (names : ScalarExpression.Environment)
    (first after : Nat) : FullResult :=
  w.integer.expressionAt (valueFrame names first after {} [] true) text p true .allElements

/-- Boolean_Initializer executes Read_Condition_Into on the normalized
declaration context, No_Functions and Ordinary_Input. The out discriminant
comes from the actual state's scalar table independently of the flow. -/
def condition (w : PhysicalWorkers) (text : Source) (s : ParserState) (cells : Storage)
    (p first after : Nat) : ConditionNative.Result :=
  let a : Workers.Inputs := ⟨text, initializerContext s first after, cells, PackageNoCalls.noFunctions, NativeInput.ordinary⟩
  w.out.read .condition a p (booleanDeclarationFacts s) s.scalarNames.length

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
