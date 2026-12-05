module

public import Silver.ScalarInitializerMainOrdinaryFunction
public import Silver.ScalarInitializerMainOrdinaryProcedure

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed MainWalk

/-- The original four function and procedure callbacks operate on the same
invocation file, including its unit-local source map in a packed application. -/
noncomputable def functionCalls (file : OriginalFile) : FunctionBodyNative.Calls :=
  ⟨ClosedPhysical.locals file, ClosedPhysical.body file false, ClosedPhysical.returned file, expression file⟩

noncomputable def procedureCalls (file : OriginalFile) : ProcedureBodyNative.Calls :=
  ⟨ClosedPhysical.locals file, ClosedPhysical.outputs file, ClosedPhysical.procedureBodyScan file false, ClosedPhysical.procedureBodyScan file true⟩

noncomputable def declarationCalls (file : OriginalFile) : MainDispatch.Calls :=
  calls (PhysicalText.objectReaders file) emptyFacts.cells (functionCalls file) (procedureCalls file)

noncomputable abbrev sourceProgram (file : OriginalFile) (schema : Packages.StateSchema)
    (globals : Integer.Analysis) (bits : Boolean.Analysis) (option : Option Source) (library : PackageBindings.Metadata) :=
  MainWalk.mainProgram file schema globals bits option library (declarationCalls file)

/-- The native opener chooses ordinary versus expression functions. Every
successful declaration constructs its body and observations from the reached
frame and earlier callable catalogue, including definitions unused by Main. -/
theorem sourceCallables {p : MainWalk.Program} {s : MainWalk.Cursor} (valid : p.file.Valid)
    (first : p.file.first ≤ s.parser.position) (ready : Ready p s) (frame : NativeFrame p s)
    (functions : p.function = functionCalls p.file) (procedures : p.procedure = procedureCalls p.file) : Callables p s where
  function accepted := by
    by_cases ordinary : fixedAfter p.file.prefixBytes (functionHeaderFrame p.file.prefixBytes s.parser p.arguments).position "(" false = 0
    · exact .inl (ordinaryFunction valid frame.valid first ready.functions frame.functions.locals
        (congrArg FunctionBodyNative.Calls.locals functions) (congrArg FunctionBodyNative.Calls.body functions)
        (congrArg FunctionBodyNative.Calls.returned functions) ordinary accepted)
    · exact .inr (expressionAt valid frame.valid first frame.functions
        (congrArg FunctionBodyNative.Calls.expression functions) ordinary accepted)
  procedure accepted := ordinaryProcedure valid frame.valid first ready.functions frame.functions frame.procedures
    (congrArg ProcedureBodyNative.Calls.locals procedures) (congrArg ProcedureBodyNative.Calls.outputs procedures)
    (congrArg ProcedureBodyNative.Calls.bodyTail procedures) (congrArg ProcedureBodyNative.Calls.readBody procedures) accepted

theorem sourceReaders {file : OriginalFile} (valid : file.Valid) (schema : Packages.StateSchema) (globals : Integer.Analysis)
    (bits : Boolean.Analysis) (option : Option Source) (library : PackageBindings.Metadata) :
    let p := sourceProgram file schema globals bits option library
    RoutineReaders p (NativeFrame (PhysicalText.mainProgram p)) :=
  fun _ first _ ready frame => sourceCallables valid first ready frame rfl rfl

end Silver.ScalarFunctions.Initializers.MainPhysical
