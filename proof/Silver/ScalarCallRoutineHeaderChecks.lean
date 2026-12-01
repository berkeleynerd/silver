module

public import Silver.FunctionDeclarationSource
public import Silver.ProcedureDeclarationHelperSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.RoutineHeaders
open SourceBridge Compose

/-- Both ordinary and expression routines use these existing native helpers
before beginning the declaration body. Their interpreted trees and complete
helper contracts come from the two original declaration proofs. -/
inductive Helper
  | functionTypeAt | formalTypeAt | parameterStep | parametersModel | parametersAt
  | appendParameter | appendArrayParameterModel | appendArrayParameter | parameterFrameModel | parameterFrame
  | procedureParameterStep | procedureParametersModel | procedureParametersAt | appendProcedureParameter | procedureInputFrameModel | procedureInputFrame

def Helper.name : Helper → String
  | .functionTypeAt => "function_type_at"
  | .formalTypeAt => "formal_type_at"
  | .parameterStep => "parameter_step"
  | .parametersModel => "parameters_model"
  | .parametersAt => "parameters_at"
  | .appendParameter => "append_parameter"
  | .appendArrayParameterModel => "append_array_parameter_model"
  | .appendArrayParameter => "append_array_parameter"
  | .parameterFrameModel => "parameter_frame_model"
  | .parameterFrame => "parameter_frame"
  | .procedureParameterStep => "procedure_parameter_step"
  | .procedureParametersModel => "procedure_parameters_model"
  | .procedureParametersAt => "procedure_parameters_at"
  | .appendProcedureParameter => "append_procedure_parameter"
  | .procedureInputFrameModel => "procedure_input_frame_model"
  | .procedureInputFrame => "procedure_input_frame"

def headers (helper : Helper) := (FunctionDeclarationNative.SourceChecks.headers ++ ProcedureDeclarationNative.HelperSourceChecks.headers).filter
  (fun item => item.1 == helper.name)

def expressions (helper : Helper) := (FunctionDeclarationNative.SourceChecks.expressions ++ ProcedureDeclarationNative.HelperSourceChecks.expressions).filter
  (fun item => item.1 == helper.name)

def ordinary (helper : Helper) := (FunctionDeclarationNative.SourceChecks.ordinary ++ FunctionDeclarationNative.SourceChecks.loops ++
  ProcedureDeclarationNative.HelperSourceChecks.ordinary ++ ProcedureDeclarationNative.HelperSourceChecks.loops).filter
  (fun item => item.1 == helper.name)

def headerMatches (tokens : List String) (item : String × String × List String) : Bool :=
  functionHeader item.1 item.2.1 tokens == some item.2.2

def expressionMatches (tokens : List String) (item : String × List String × List String) : Bool :=
  expressionDeclaration item.1 tokens == some (item.2.1, item.2.2)

def ordinaryMatches (tokens : List String) (item : String × List String) : Bool :=
  BooleanDeclarationNative.SourceChecks.ordinaryFunction item.1 tokens == some item.2

structure Checked (helper : Helper) (tokens : List String) : Prop where
  headers : (RoutineHeaders.headers helper).all (headerMatches tokens) = true
  expressions : (RoutineHeaders.expressions helper).all (expressionMatches tokens) = true
  ordinary : (RoutineHeaders.ordinary helper).all (ordinaryMatches tokens) = true

theorem Checked.header {helper tokens} (source : Checked helper tokens) {name stop expected}
    (selected : (name, stop, expected) ∈ RoutineHeaders.headers helper) : functionHeader name stop tokens = some expected := by
  exact eq_of_beq (List.all_eq_true.mp source.headers _ selected)

theorem Checked.expression {helper tokens} (source : Checked helper tokens) {name tree aspects}
    (selected : (name, tree, aspects) ∈ RoutineHeaders.expressions helper) : expressionDeclaration name tokens = some (tree, aspects) := by
  exact eq_of_beq (List.all_eq_true.mp source.expressions _ selected)

theorem Checked.body {helper tokens} (source : Checked helper tokens) {name tree}
    (selected : (name, tree) ∈ RoutineHeaders.ordinary helper) : BooleanDeclarationNative.SourceChecks.ordinaryFunction name tokens = some tree := by
  exact eq_of_beq (List.all_eq_true.mp source.ordinary _ selected)

end Silver.ScalarFunctions.Occurrence.Mixed.RoutineHeaders
