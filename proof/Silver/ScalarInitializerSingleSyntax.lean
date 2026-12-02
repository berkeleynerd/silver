module

public import Silver.PredicateAdapter
public import Silver.PredicateOuterCandidates
public import Silver.SourceDeclarations
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate Compose Silver.SourceBridge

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

def renderReadStatements : List String :=
  ["context", ":", "constant", "body_context", ":="] ++ Adapter.adapterFunction.context.render ++
  [";", "result", ":", "constant", "body_scan", "(", "scan", ".", "state", ".", "scalar_names", ".", "count", ")", ":="] ++
  bodyCall.render ++ [";", "begin", "return"] ++ Adapter.adapterFunction.returned.render ++ [";", "end", "read_statements", ";"]

/-- Read_Form's Static contract links its executable token loop to Form_Result.
The positive branch therefore reaches the same fully decoded Main invocation. -/
def readFormContract :=
  expectedTokens "(Source : String; Form : Form_Kind) return Scan_Result with Global => null," ++
  expectedTokens "Post => (Static => Read_Form'Result = Form_Result (Source, Form))"

structure Checked (tokens : List String) : Prop where
  forms : Source.expressionBody "tokens" tokens = some Outer.tokensBody
  helper : Source.expressionBody "step" tokens = some Compose.Expressions.stepBody.render
  statements : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_statements" tokens = some renderReadStatements
  scanStep : Source.expressionBody "scan_step" tokens = some Outer.scanStepBody.render
  suffix : Source.expressionBody "scan_suffix" tokens = some Outer.suffixBody.render
  form : Source.expressionBody "form_result" tokens = some Outer.formBody.render
  member : Source.expressionBody "is_member" tokens = some Outer.memberBody.render
  arguments : Source.expressionBody "has_arguments" tokens = some Outer.argumentsBody.render
  assigned : Source.expressionBody "has_assignment" tokens = some Outer.assignmentBody.render
  output : Source.expressionBody "has_output" tokens = some Outer.outputBody.render
  executable : functionHeader "read_form" ";" tokens = some readFormContract

def selectorContract (executable model : String) : List String :=
  expectedTokens "(Source : String) return Boolean with Global => null, Post => (Static =>" ++
    [executable, "'", "result", "=", model, "(", "source", ")", ")"]

/-- These are the public executable selectors whose verified Static postconditions
identify the four queries over the original Main forms. -/
structure SpecChecked (tokens : List String) : Prop where
  forms : typeDeclaration "form_kind" tokens = some ["(", "direct_form", ",", "argument_form", ")"]
  argumentForm : Source.expressionBody "is_argument_form" tokens = some ["form", "=", "argument_form"]
  member : functionHeader "accepts" ";" tokens = some (selectorContract "accepts" "is_member")
  arguments : functionHeader "uses_arguments" ";" tokens = some (selectorContract "uses_arguments" "has_arguments")
  assigned : functionHeader "uses_assignment" ";" tokens = some (selectorContract "uses_assignment" "has_assignment")
  output : functionHeader "uses_output" ";" tokens = some (selectorContract "uses_output" "has_output")

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
