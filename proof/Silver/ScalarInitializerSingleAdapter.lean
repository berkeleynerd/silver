module

public import Silver.ScalarInitializerMainRun
public import Silver.ScalarInitializerMainSingle
public import Silver.ScalarInitializerMainHeaderCalls
public import Silver.PredicateOuterExpressions
public import Silver.ComposeModelCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate Compose Occurrence Occurrence.Mixed ApplicationPackages

/-- Read_Body's actual final arguments are Main_Catalog (Scan.State) and
Scan.State.Procedures. The original Context_Of retains both argument offsets. -/
structure BodyCall where
  context : Adapter.Expr Native.Context
  before : Adapter.Expr BodyScan
  stop : Adapter.Expr BodyStop
  catalogState : Adapter.Expr ParserState
  procedures : Adapter.Expr ProcedureBindings.Metadata

def bodyCall : BodyCall := ⟨.context, .bodyOf .scan, .choose (.tokenEqual (.word "else")) (.stopValue .elseOnly) (.stopValue .endOnly),
  .field .scanState .scan, .field .stateProcedures (.field .scanState .scan)⟩

def BodyCall.render (call : BodyCall) : List String :=
  Compose.Expressions.call "read_body" [["text"], call.context.render, call.before.render, call.stop.render,
    Compose.Expressions.call "main_catalog" [call.catalogState.render], call.procedures.render]

noncomputable def BodyCall.eval (call : BodyCall) (frame : Adapter.Frame) : BodyScan :=
  let root := call.context.eval BodyNative.modelCalls frame
  let before := call.before.eval BodyNative.modelCalls frame
  let stop := call.stop.eval BodyNative.modelCalls frame
  let catalog := mainCatalog (call.catalogState.eval BodyNative.modelCalls frame) {}
  let procedures := call.procedures.eval BodyNative.modelCalls frame
  (statementTail .ordinary (.single frame.text) root frame.text root.model (applicationOf before) stop true catalog procedures).scan

def renderReadStatements : List String :=
  ["context", ":", "constant", "body_context", ":="] ++ Adapter.adapterFunction.context.render ++
  [";", "result", ":", "constant", "body_scan", "(", "scan", ".", "state", ".", "scalar_names", ".", "count", ")", ":="] ++
  bodyCall.render ++ [";", "begin", "return"] ++ Adapter.adapterFunction.returned.render ++ [";", "end", "read_statements", ";"]

noncomputable def evalReadStatements (frame : Adapter.Frame) : ScanResult :=
  let entered := {frame with context := Adapter.adapterFunction.context.eval BodyNative.modelCalls frame}
  let done := {entered with result := bodyCall.eval entered}
  Adapter.adapterFunction.returned.eval BodyNative.modelCalls done

noncomputable def readStatements (text : Source) (scan : ScanResult) (token : ShellToken) :=
  evalReadStatements {text, scan, token}

theorem readEnd (text : Source) (start : ScanResult) :
    let out := mainScan (.single text) .ordinary start {}
    readStatements text start (.word "end") =
      (if out.scan.position = 0 ∨ !completed out.scan.facts.path then invalidScan else expandBody start.state out.scan) := by
  let out := mainScan (.single text) .ordinary start {}
  change (if decide (out.scan.position = 0) || !completed out.scan.facts.path then invalidScan else
      Adapter.expand (Adapter.contextOf start) out.scan start.state) = _
  simp only [Bool.or_eq_true, decide_eq_true_eq, Adapter.expand_model]
  rfl

/-- The optional library parameter of Read_Declarations defaults to the
empty library. No Main object has been installed before this shell token. -/
noncomputable def declared (text : Source) (state : ParserState) (argument : Bool) : ParserState :=
  (readDeclarations (.single text) ⟨state, emptyFacts.cells⟩ argument {}).control

noncomputable def helperSymbols (budget : Source → Bool) : (s : Compose.Expressions.Function) → s.type.meaning
  | .readDeclarations => declared
  | .workBudget => budget
  | fn => Compose.Expressions.modelCalls.function fn

noncomputable def helpers (budget : Source → Bool) : Compose.Expressions.Calls :=
  {Compose.Expressions.modelCalls with function := helperSymbols budget}

noncomputable def nativeStep (budget : Source → Bool) (text : Source) (form : Compose.Form) (token : ShellToken) (state : ParserState) :=
  Compose.Expressions.stepBody.eval (helpers budget) (Compose.Expressions.Context.locals {text, form, token, state})

noncomputable def parserStep (budget : Source → Bool) (text : Source) (form : Predicate.Form) :=
  nativeStep budget text form.helper

set_option backward.dsimp.instances true

theorem fixed (budget : Source → Bool) (text : Source) (form : Predicate.Form) (spelling : String) (word : Bool)
    (s : ParserState) (present : s.position ≠ 0) :
    parserStep budget text form (.fixed spelling word) s = {s with position := fixedAfter text s.position spelling word} := by
  change (if decide (s.position = 0) then invalidState else {s with position := fixedAfter text s.position spelling word}) = _
  simp only [present, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem context (budget : Source → Bool) (text : Source) (form : Predicate.Form) :
    parserStep budget text form .contextClauses initialState =
      {initialState with position := Names.contextAfter text form.hasArguments} := by cases form <;> rfl

theorem argument (budget : Source → Bool) (text : Source) (form : Predicate.Form) (s : ParserState) (present : s.position ≠ 0) :
    parserStep budget text form .argumentDeclaration s = argumentAt text s := by
  change (if decide (s.position = 0) then _ else argumentAt text s) = _
  simp only [present, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem declarations (budget : Source → Bool) (text : Source) (form : Predicate.Form) (s : ParserState) (present : s.position ≠ 0) :
    parserStep budget text form .declarations s = declared text s form.hasArguments := by
  cases form <;> change (if decide (s.position = 0) then _ else declared text s _) = _ <;>
    simp only [present, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
