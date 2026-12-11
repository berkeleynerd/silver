module

public import Silver.ProcedureMetadataNative
public import Silver.ProcedureBindingsNativeEquations

@[expose] public section

/-! The direct-use selectors observe the same accepted form as the routine
tables. Local declarations contribute their own direct uses, including unused
bodies; a callee's transitive summary is deliberately not a caller import. -/
namespace Silver.Predicate.ProcedureDirectUsesNative
open Compose
open ProcedureMetadataNative (Reader ScanExpr)

structure Calls where
  form : Reader → Source → Form → ScanResult
  unitUses : Names.OperationSet → ProcedureBindings.Metadata → Names.OperationSet
  selected : ParserState → Bool → Names.OperationSet
  model : Source → Bool → Names.OperationSet
  executable : Source → Bool → Names.OperationSet

abbrev Locals := String → ScanResult

def readScan (scan : ScanExpr) (calls : Calls) (text : Source) (locals : Locals) : ScanResult :=
  match scan with
  | .call reader form => calls.form reader text form
  | .variable name => locals name

inductive StateExpr
  | argument
  | scan (value : ScanExpr)

def StateExpr.eval (calls : Calls) (text : Source) (state : ParserState) (locals : Locals) : StateExpr → ParserState
  | .argument => state
  | .scan value => (readScan value calls text locals).state

def StateExpr.render : StateExpr → List String
  | .argument => ["state"]
  | .scan value => value.render ++ [".", "state"]

def StateExpr.scoped (scope : List String) : StateExpr → Bool
  | .argument => scope.contains "state"
  | .scan value => value.scoped scope

inductive Expr
  | empty
  | direct (state : StateExpr)
  | unit (state : StateExpr)
  | selected (state : StateExpr)
  | includeLocals (yes no : Expr)
  | choose (scan : ScanExpr) (yes no : Expr)
  | accepted (scan : ScanExpr) (yes : Expr) (other : ScanExpr) (otherYes no : Expr)

def Expr.eval (calls : Calls) (text : Source) (state : ParserState) (includeLocal : Bool)
    (locals : Locals) : Expr → Names.OperationSet
  | .empty => {}
  | .direct value => (value.eval calls text state locals).directUses
  | .unit value => let value := value.eval calls text state locals
      calls.unitUses value.directUses value.procedures
  | .selected value => calls.selected (value.eval calls text state locals) includeLocal
  | .includeLocals yes no => if includeLocal then yes.eval calls text state includeLocal locals
      else no.eval calls text state includeLocal locals
  | .choose scan yes no => if (readScan scan calls text locals).state.position ≠ 0 then
      yes.eval calls text state includeLocal locals else no.eval calls text state includeLocal locals
  | .accepted scan yes other otherYes no =>
      if (readScan scan calls text locals).state.position ≠ 0 then yes.eval calls text state includeLocal locals
      else if (readScan other calls text locals).state.position ≠ 0 then otherYes.eval calls text state includeLocal locals
      else no.eval calls text state includeLocal locals

/-- All conditional expressions carry their own parentheses. The other forms
are a constant, selected components, or fully delimited calls; no infix operand
can be smuggled through a primary-expression fallback. -/
def Expr.render : Expr → List String
  | .empty => ["names", ".", "no_operations"]
  | .direct state => state.render ++ [".", "direct_uses"]
  | .unit state => ["procedures", ".", "unit_uses", "("] ++ state.render ++
      [".", "direct_uses", ","] ++ state.render ++ [".", "procedures", ")"]
  | .selected state => ["selected_uses", "("] ++ state.render ++ [",", "include_local_procedures", ")"]
  | .includeLocals yes no => ["(", "if", "include_local_procedures", "then"] ++ yes.render ++
      ["else"] ++ no.render ++ [")"]
  | .choose scan yes no => ["(", "if"] ++ ProcedureMetadataNative.acceptedTokens scan ++
      ["then"] ++ yes.render ++ ["else"] ++ no.render ++ [")"]
  | .accepted scan yes other otherYes no => ["(", "if"] ++ ProcedureMetadataNative.acceptedTokens scan ++
      ["then"] ++ yes.render ++ ["elsif"] ++ ProcedureMetadataNative.acceptedTokens other ++
      ["then"] ++ otherYes.render ++ ["else"] ++ no.render ++ [")"]

def Expr.scoped (scope : List String) : Expr → Bool
  | .empty => true
  | .direct state | .unit state => state.scoped scope
  | .selected state => state.scoped scope && scope.contains "include_local_procedures"
  | .includeLocals yes no => scope.contains "include_local_procedures" && yes.scoped scope && no.scoped scope
  | .choose scan yes no => scan.scoped scope && yes.scoped scope && no.scoped scope
  | .accepted scan yes other otherYes no => scan.scoped scope && yes.scoped scope &&
      other.scoped scope && otherYes.scoped scope && no.scoped scope

inductive Command
  | returned (value : Expr)
  | letScan (name : String) (value : ScanExpr) (body : Command)
  | beginBody (body : Command)
  | block (body : Command)
  | guard (scan : ScanExpr) (value : Expr) (body : Command)

def Command.eval (calls : Calls) (text : Source) (includeLocal : Bool) (locals : Locals) :
    Command → Names.OperationSet
  | .returned value => value.eval calls text initialState includeLocal locals
  | .letScan name value body => body.eval calls text includeLocal
      (fun key => if key = name then readScan value calls text locals else locals key)
  | .beginBody body | .block body => body.eval calls text includeLocal locals
  | .guard scan value body => if (readScan scan calls text locals).state.position ≠ 0 then
      value.eval calls text initialState includeLocal locals else body.eval calls text includeLocal locals

def Command.render : Command → List String
  | .returned value => ["return"] ++ value.render ++ [";"]
  | .letScan name value body => [name, ":", "constant", "scan_result", ":="] ++ value.render ++ [";"] ++ body.render
  | .beginBody body => ["begin"] ++ body.render
  | .block body => ["declare"] ++ body.render ++ ["end", ";"]
  | .guard scan value body => ["if"] ++ ProcedureMetadataNative.acceptedTokens scan ++
      ["then", "return"] ++ value.render ++ [";", "end", "if", ";"] ++ body.render

def Command.scoped (scope : List String) : Command → Bool
  | .returned value => value.scoped scope
  | .letScan name value body => !scope.contains name && value.scoped scope && body.scoped (name :: scope)
  | .beginBody body | .block body => body.scoped scope
  | .guard scan value body => scan.scoped scope && value.scoped scope && body.scoped scope

def selectedBody : Expr := .includeLocals (.unit .argument) (.direct .argument)

def modelBody : Expr :=
  .accepted (.call .model .direct) (.selected (.scan (.call .model .direct)))
    (.call .model .argument) (.selected (.scan (.call .model .argument))) .empty

def executableBody : Command :=
  .letScan "direct" (.call .executable .direct) <|
    .beginBody <| .guard (.variable "direct") (.selected (.scan (.variable "direct"))) <|
    .block <| .letScan "argument" (.call .executable .argument) <|
    .beginBody <| .returned <|
      .choose (.variable "argument") (.selected (.scan (.variable "argument"))) .empty

def selectedUses (state : ParserState) (includeLocal : Bool) : Names.OperationSet :=
  if includeLocal then ProcedureBindings.unitUses state.directUses state.procedures else state.directUses

def select (read : Source → Form → ScanResult) (text : Source) (includeLocal : Bool) : Names.OperationSet :=
  if (read text .direct).state.position ≠ 0 then selectedUses (read text .direct).state includeLocal
  else if (read text .argument).state.position ≠ 0 then selectedUses (read text .argument).state includeLocal
  else {}

structure Equations (calls : Calls) : Prop where
  selected : ∀ state includeLocal, ProcedureBindings.Native.MetadataType state.procedures → calls.selected state includeLocal =
    selectedBody.eval calls [] state includeLocal (fun _ => initialScan)
  model : ∀ text includeLocal, calls.model text includeLocal =
    modelBody.eval calls text initialState includeLocal (fun _ => initialScan)
  executable : ∀ text includeLocal, calls.executable text includeLocal =
    executableBody.eval calls text includeLocal (fun _ => initialScan)

theorem selected_denotation (calls : Calls) (state : ParserState) (includeLocal : Bool)
    (unit : calls.unitUses state.directUses state.procedures = ProcedureBindings.unitUses state.directUses state.procedures) :
    selectedBody.eval calls [] state includeLocal (fun _ => initialScan) = selectedUses state includeLocal := by
  cases includeLocal <;> simp only [selectedBody, Expr.eval, StateExpr.eval, selectedUses, Bool.false_eq_true,
    ↓reduceIte, unit]

theorem model_denotation (calls : Calls) (text : Source) (includeLocal : Bool)
    (selected : ∀ form, calls.selected (calls.form .model text form).state includeLocal =
      selectedUses (calls.form .model text form).state includeLocal) :
    modelBody.eval calls text initialState includeLocal (fun _ => initialScan) =
      select (calls.form .model) text includeLocal := by
  simp only [modelBody, Expr.eval, StateExpr.eval, readScan, select, selected]

theorem executable_denotation (calls : Calls) (text : Source) (includeLocal : Bool)
    (selected : ∀ form, calls.selected (calls.form .executable text form).state includeLocal =
      selectedUses (calls.form .executable text form).state includeLocal) :
    executableBody.eval calls text includeLocal (fun _ => initialScan) =
      select (calls.form .executable) text includeLocal := by
  simp only [executableBody, Command.eval, Expr.eval, StateExpr.eval, readScan, select, ↓reduceIte, selected]

theorem checked_scope : selectedBody.scoped ["state", "include_local_procedures"] = true ∧
    modelBody.scoped ["source", "include_local_procedures"] = true ∧
    executableBody.scoped ["source", "include_local_procedures"] = true := by decide +kernel

end Silver.Predicate.ProcedureDirectUsesNative
