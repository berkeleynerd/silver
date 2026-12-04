module

public import Silver.ProcedureDirectUsesNative
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.Predicate.ProcedureDirectUsesNative.SourceChecks
open Silver.SourceBridge

def specHeaders : List (String × List String) := [
  ("direct_uses_model", expectedTokens "(Source : String; Include_Local_Procedures : Boolean := True) return Silver_Names.Operation_Set with Ghost => Static, Global => null"),
  ("direct_uses", expectedTokens "(Source : String; Include_Local_Procedures : Boolean := True) return Silver_Names.Operation_Set with Global => null, Post => (Static => Direct_Uses'Result = Direct_Uses_Model (Source, Include_Local_Procedures))")]

def bodyHeaders : List (String × String × List String) := [
  ("selected_uses", "is", expectedTokens "(State : Parser_State; Include_Local_Procedures : Boolean) return Names.Operation_Set"),
  ("direct_uses_model", "is", expectedTokens "(Source : String; Include_Local_Procedures : Boolean := True) return Names.Operation_Set"),
  ("direct_uses", "is", expectedTokens "(Source : String; Include_Local_Procedures : Boolean := True) return Names.Operation_Set"),
  ("read_form", ";", expectedTokens "(Source : String; Form : Form_Kind) return Scan_Result with Global => null, Post => (Static => Read_Form'Result = Form_Result (Source, Form))")]

/-- Only expression-declaration enclosing parentheses are removed. All nested
conditional/call parentheses remain part of the checked source expression. -/
def expressionTokens (value : Expr) : List String := (value.render.drop 1).dropLast

structure Checked (specification implementation : List String) : Prop where
  scope : selectedBody.scoped ["state", "include_local_procedures"] = true ∧
    modelBody.scoped ["source", "include_local_procedures"] = true ∧
    executableBody.scoped ["source", "include_local_procedures"] = true
  specHeaders : ∀ item ∈ specHeaders, functionHeader item.1 ";" specification = some item.2
  bodyHeaders : ∀ item ∈ bodyHeaders, functionHeader item.1 item.2.1 implementation = some item.2.2
  selected : expressionDeclaration "selected_uses" implementation =
    some (expressionTokens selectedBody, expectedTokens "with Global => null")
  model : expressionDeclaration "direct_uses_model" implementation = some (expressionTokens modelBody, [])
  executable : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "direct_uses" implementation =
    some (executableBody.render ++ ["end", "direct_uses", ";"])

end Silver.Predicate.ProcedureDirectUsesNative.SourceChecks
