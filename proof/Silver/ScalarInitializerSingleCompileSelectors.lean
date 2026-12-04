module

public import Silver.PredicateOuterExpressions
public import Silver.SourceDeclarations
public import Silver.ProcedureMetadataNative
public import Silver.ProcedureDirectUsesSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate
open Silver.SourceBridge (expectedTokens functionHeader)

/-- Both metadata models select the first successful Form_Result and project
one parser field. Form_Kind declares Direct_Form before Argument_Form. -/
inductive RoutineTable | functions | procedures

def RoutineTable.Result : RoutineTable → Type
  | .functions => FunctionBindings.Metadata | .procedures => ProcedureBindings.Metadata

def RoutineTable.field : RoutineTable → String
  | .functions => "functions" | .procedures => "procedures"

def RoutineTable.project (table : RoutineTable) (state : ParserState) : table.Result :=
  match table with | .functions => state.functions | .procedures => state.procedures

def RoutineTable.empty (table : RoutineTable) : table.Result :=
  match table with | .functions => {} | .procedures => {}

structure MetadataSelector where
  first : Predicate.Form
  second : Predicate.Form

def metadataSelector : MetadataSelector := ⟨.direct, .argument⟩

def MetadataSelector.eval (selector : MetadataSelector) (table : RoutineTable)
    (read : Source → Predicate.Form → ScanResult) (text : Source) : table.Result :=
  let first := read text selector.first
  let second := read text selector.second
  if first.state.position ≠ 0 then table.project first.state
  else if second.state.position ≠ 0 then table.project second.state else table.empty

def MetadataSelector.render (selector : MetadataSelector) (table : RoutineTable) : List String :=
  let first := ProcedureMetadataNative.ScanExpr.call .model selector.first
  let second := ProcedureMetadataNative.ScanExpr.call .model selector.second
  let field := [".", "state", ".", table.field]
  ["if"] ++ ProcedureMetadataNative.acceptedTokens first ++ ["then"] ++ first.render ++ field ++
    ["elsif"] ++ ProcedureMetadataNative.acceptedTokens second ++ ["then"] ++ second.render ++ field ++
    ["else", table.field, ".", "empty_metadata"]

def metadataContract (executable model result : String) : List String :=
  expectedTokens "(Source : String) return" ++ [result, ".", "metadata"] ++
    expectedTokens "with Global => null, Post => (Static =>" ++
      [executable, "'", "result", "=", model, "(", "source", ")", ")"]

def metadataModelHeader (result : String) : List String :=
  expectedTokens "(Source : String) return" ++ [result, ".", "metadata"] ++
    expectedTokens "with Ghost => Static, Global => null"

structure MetadataChecked (specification implementation : List String) : Prop where
  functionModel : functionHeader "function_model" ";" specification =
    some (metadataModelHeader "silver_function_bindings")
  procedureModel : functionHeader "procedure_model" ";" specification =
    some (metadataModelHeader "silver_procedure_bindings")
  functions : Silver.SourceBridge.expressionDeclaration "function_model" implementation = some (metadataSelector.render .functions, [])
  procedures : Silver.SourceBridge.expressionDeclaration "procedure_model" implementation = some (metadataSelector.render .procedures, [])
  localFunctions : functionHeader "local_functions" ";" specification =
    some (metadataContract "local_functions" "function_model" "silver_function_bindings")
  localProcedures : functionHeader "local_procedures" ";" specification =
    some (metadataContract "local_procedures" "procedure_model" "silver_procedure_bindings")
  directUses : ProcedureDirectUsesNative.SourceChecks.Checked specification implementation

/-- Results of the public calls on the very same single-unit Source passed to
Compile. Direct_Uses keeps both owner-only and whole-unit projections. -/
structure PublicResults where
  accepts : Bool
  arguments : Bool
  assigned : Bool
  output : Bool
  functions : FunctionBindings.Metadata
  procedures : ProcedureBindings.Metadata
  directUses : Bool → Names.OperationSet

/-- Interpret the verified executable postconditions by their ghost bodies.
All selectors call the same raw Form_Result. -/
structure PublicContracts (native : Outer.Calls) (text : Source) (result : PublicResults) : Prop where
  accepts : result.accepts = Outer.memberBody.eval native text
  arguments : result.arguments = Outer.argumentsBody.eval native text
  assigned : result.assigned = Outer.assignmentBody.eval native text
  output : result.output = Outer.outputBody.eval native text
  functions : result.functions = metadataSelector.eval .functions native.formResult text
  procedures : result.procedures = metadataSelector.eval .procedures native.formResult text
  directUses : result.directUses = ProcedureDirectUsesNative.select native.formResult text

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
