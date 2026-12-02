module

public import Silver.ScalarWorkerDeclarationClosed
public import Silver.ScalarWorkerDeclarationText
public import Silver.ScalarWorkerDeclarationArrays
public import Silver.ScalarWorkerStatementCalls
public import Silver.ScalarInitializerMainSourceReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

/-- Closed statement interpretation shared with the original function and
procedure declaration wrappers. -/
abbrev ClosedBody := OriginalFile → Bool → Source → ParseContext → BodyScan → BodyStop →
  Visibility.Catalog → ProcedureBindings.Metadata → BodyScan

namespace Declaration

def routineInputs (text : Source) (c : ParseContext) (catalog : Visibility.Catalog) : Workers.Inputs :=
  ⟨text, ClosedPhysical.nativeContext c, ArrayBindings.InitializerCells.ofList [], catalog, NativeInput.ordinary⟩

def returned (w : PhysicalWorkers) (invocation : OriginalFile) (text : Source) (c : ParseContext)
    (scan : BodyScan) (mark : FunctionTypeResult) (catalog : Visibility.Catalog) : NativeInput.Result :=
  let file := CatalogOperands.fileAt invocation text
  RoutineReturn.implementation.eval (w.inputCalls file (routineInputs text c catalog) scan.facts)
    mark (fixedAfter text scan.position "return" true)

def expression (w : PhysicalWorkers) (invocation : OriginalFile) (text : Source) (c : ParseContext)
    (p : Nat) (mark : FunctionTypeResult) (catalog : Visibility.Catalog) : NativeInput.Result :=
  let file := CatalogOperands.fileAt invocation text
  let f := ActiveFlow.initial c.scalarNames (Predicate.initialFacts c.hasArguments)
  ExpressionFunctions.NativeBody.implementation.eval text (w.inputCalls file (routineInputs text c catalog) f)
    mark (fixedAfter text p "(" false)

def outputStep (w : PhysicalWorkers) (file : OriginalFile) (readFrame current : ParserState)
    (formal : ProcedureBindings.Formal) (count : Nat) (catalog : Visibility.Catalog) : ParserState :=
  let c := procedurePrefixContext readFrame count
  let calls := w.inputCalls file (routineInputs file.prefixBytes c catalog) (procedurePrefixFacts readFrame count)
  OutputPrefix.finish file.prefixBytes current formal
    (NativeInput.implementation.eval calls (procedurePrefixFormal formal) (OutputPrefix.inputStart file.prefixBytes current))

/-- The original formal window and input frame stay fixed. A successful
output advances the current parser that supplies the next assignment. -/
def outputRun (w : PhysicalWorkers) (file : OriginalFile) (readFrame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) : List ProcedureBindings.Formal → ParserState → ParserState
  | formals, current =>
    if current.position = 0 then invalidState else
      match formals with
      | [] => current
      | formal :: rest =>
        if formal.mode ≠ .output then outputRun w file readFrame count catalog rest current
        else outputRun w file readFrame count catalog rest (outputStep w file readFrame current formal count catalog)

def outputs (w : PhysicalWorkers) (invocation : OriginalFile) (text : Source) (frame : ParserState)
    (count : Nat) (catalog : Visibility.Catalog) : ParserState :=
  outputRun w (CatalogOperands.fileAt invocation text) frame count catalog (OutputPrefix.formalWindow frame) frame

def functions (w : PhysicalWorkers) (body : ClosedBody) (file : OriginalFile) : FunctionBodyNative.Calls :=
  ⟨closedLocals w file, body file false, returned w file, expression w file⟩

def procedures (w : PhysicalWorkers) (body : ClosedBody) (file : OriginalFile) : ProcedureBodyNative.Calls :=
  ⟨closedLocals w file, outputs w file, body file false, body file true⟩

def read (w : PhysicalWorkers) (body : ClosedBody) (file : OriginalFile) (s : State)
    (arguments : Bool) (library : PackageBindings.Metadata) : State :=
  MainPhysical.declaration (objectReaders w s.control) (functions w body file) (procedures w body file)
    file.prefixBytes s arguments library

/-- Declarations_At carries the complete parser and physical initializer
pool into the next iteration and checks the begin token before dispatch. -/
def scan (w : PhysicalWorkers) (body : ClosedBody) (file : OriginalFile) (arguments : Bool)
    (info : PackageBindings.Metadata) : Nat → State → State
  | 0, _ => NativeArrayObjects.invalid
  | n + 1, state =>
    if state.control.position = 0 then NativeArrayObjects.invalid
    else if fixedAfter file.prefixBytes state.control.position "begin" true ≠ 0 then state
    else
      let next := read w body file state arguments info
      if next.control.position = 0 then NativeArrayObjects.invalid else scan w body file arguments info n next

end Declaration

def readDeclarations (w : PhysicalWorkers) (body : ClosedBody) (file : OriginalFile) (state : State)
    (arguments : Bool) (info : PackageBindings.Metadata) : State :=
  Declaration.scan w body file arguments info (remainingAt file.prefixBytes state.control.position + 1) state

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
