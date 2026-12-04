module

public import Silver.ApplicationPackageBodiesTailReading
public import Silver.ScalarCallableVisibility
public import Silver.PredicateAdapter
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ApplicationTail
open ApplicationNative ApplicationPackages ApplicationPackageBodies

inductive Fn : Ty → Type
  | atStop : Fn (.arrow .source (.arrow .number (.arrow .bodyStop .truth)))
  | statement : Fn (.arrow .source (.arrow .parseContext (.arrow .appScan (.arrow .functions (.arrow .procedures .appScan)))))
  | invalid : Fn (.arrow .appScan .appScan)
  | valid : Fn (.arrow .source (.arrow .parseContext (.arrow .bodyScan .truth)))

def names : FunctionNames Fn
  | _, .atStop => ["at_body_stop"] | _, .statement => ["application_statement"]
  | _, .invalid => ["invalid_application"] | _, .valid => ["valid_body"]

abbrev Reader := Source → Predicate.ParseContext → ApplicationScan → Visibility.Catalog → ProcedureBindings.Metadata → ApplicationScan

/-- The tail only passes its immutable catalogue to the statement reader. The
typed command language stores its local-function field. The call interpreter
carries the other four fields of this same invocation. -/
def functions (catalog : Visibility.Catalog) (read : Reader) (valid : Tail.ValidBody) : Calls Fn
  | _, .atStop => Predicate.atBodyStop
  | _, .statement => fun text ctx scan locals procedures => read text ctx scan {catalog with locals} procedures
  | _, .invalid => invalidApplication
  | _, .valid => valid

abbrev C := Statements.Command Fn
abbrev E := Expr Fn
abbrev text : E .source := .variable "text"
abbrev context : E .parseContext := .variable "context"
abbrev input : E .appScan := .variable "input"
abbrev result : E .appScan := .variable "result"
abbrev scan : E .bodyScan := .field .applicationScan result
abbrev position : E .number := .field .scanPosition scan
abbrev invalid : C := .returned (.app (.function .invalid) result)
abbrev step : E .appScan := .app (.app (.app (.app (.app (.function .statement) text) context) result)
  (.variable "catalog")) (.variable "procedure_catalog")
abbrev test : E .truth := .andThen (.ne position (.number 0))
  (.not (.app (.app (.app (.function .atStop) text) position) (.variable "stop")))

def declarations : List (Declaration Fn) := [
  {type := .appScan, name := "result", typeName := ["application_scan"], constraint := some (.property .appScanCount input),
   initial := some input},
  {type := .number, name := "before", typeName := ["literal_position"], initial := none},
  {type := .truth, name := "seen", typeName := ["boolean"], initial := some (.truth false)}]

def iteration : C := .list [
  .invariant (.app (.app (.app (.function .valid) text) context) scan),
  .invariant (.ge position (.field .scanPosition (.field .applicationScan input))),
  .invariant (.truthEq (.field .applicationAllowProcedureCalls result) (.field .applicationAllowProcedureCalls input)),
  .increases position,
  .assign (.variable "before") position,
  .assign (.variable "result") step,
  .choose (.le position (.variable "before")) invalid .nothing,
  .assign (.variable "seen") (.truth true)]

def ending : C := .sequence
  (.choose (.orElse (.eq position (.number 0)) (.group (.andThen (.variable "require_one") (.not (.variable "seen")))))
    invalid .nothing)
  (.returned result)

def body : Statements.Body Fn := ⟨"application_tail", declarations, .sequence (.whileLoop test iteration) ending⟩

abbrev parameters : FunctionParameters Fn := fun _ => []
abbrev scope : Scope := [(.source, "text"), (.parseContext, "context"), (.appScan, "input"),
  (.bodyStop, "stop"), (.truth, "require_one"), (.functions, "catalog"), (.procedures, "procedure_catalog")]

theorem checked_tree : body.checked names parameters scope = true := by decide +kernel

/-- Specialize the existing application-tail loop denotation to this statement
reader. Both interpretations receive the full catalogue of this invocation. -/
def calls (catalog : Visibility.Catalog) (read : Reader) : TailCalls where
  atBodyStop := Predicate.atBodyStop
  applicationStatement text ctx scan _ locals procedures := read text ctx scan {catalog with locals} procedures

theorem body_meaning (catalog : Visibility.Catalog) (read : Reader) (valid : Tail.ValidBody)
    (procedures : Statements.Procedures) (fuel : Nat) (locals : Locals) :
    body.eval (functions catalog read valid) procedures fuel locals =
      tailFuel (Tail.reader (calls catalog read) (Tail.invocation locals)) fuel ⟨locals .appScan "input", false⟩ := by
  exact Tail.body_meaning (calls catalog read) valid procedures fuel locals

structure Frame where
  text : Source
  context : Predicate.ParseContext
  catalog : Visibility.Catalog
  procedures : ProcedureBindings.Metadata

def Frame.invocation (frame : Frame) (stop : Predicate.BodyStop) (required : Bool) : Tail.Context :=
  ⟨frame.text, frame.context, frame.catalog.library, stop, required, frame.catalog.locals, frame.procedures⟩

def Frame.statement (frame : Frame) (read : Reader) (input : ApplicationScan) :=
  read frame.text frame.context input frame.catalog frame.procedures

theorem statement_at (frame : Frame) (read : Reader) (stop : Predicate.BodyStop) (required : Bool) (state : TailState) :
    Tail.statement (calls frame.catalog read) (frame.invocation stop required) state = frame.statement read state.value := rfl

open SourceBridge (expectedTokens)

def headerTokens : List String :=
  expectedTokens "(Text : String; Context : Body_Context; Input : Application_Scan;" ++
  expectedTokens "Stop : Body_Stop; Require_One : Boolean; Catalog : Function_Catalog;" ++
  expectedTokens "Procedure_Catalog : Procedures.Metadata) return Application_Scan with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
  expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan)" ++
  expectedTokens "and then Valid_Function_Catalog (Text, Catalog)" ++
  expectedTokens "and then Procedures.Valid_Metadata (Text, Procedure_Catalog)," ++
  expectedTokens "Post => Application_Tail'Result.Count = Input.Count" ++
  expectedTokens "and then Application_Tail'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls" ++
  expectedTokens "and then Valid_Body (Text, Context, Application_Tail'Result.Scan)" ++
  expectedTokens "and then (Application_Tail'Result.Scan.Position = 0" ++
  expectedTokens "or else Application_Tail'Result.Scan.Position >= Input.Scan.Position)," ++
  expectedTokens "Subprogram_Variant => (Decreases => (Text'Last + 1) - Input.Scan.Position, Decreases => 2)"

/-- All physical source guards are checked on the original operator tokens.
At_Body_Stop is the existing interpreted keyword selector. -/
structure Checked (tokens : List String) : Prop where
  signature : SourceBridge.functionHeader "application_tail" "is" tokens = some headerTokens
  implementation : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "application_tail" tokens = some (body.render names)
  stopSpec : SourceBridge.functionHeader "at_body_stop" ";" tokens = some
    (expectedTokens "(Text : String; Position : Literal_Position; Stop : Body_Stop) return Boolean" ++
     expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
     expectedTokens "and then Position <= Text'Last + 1")
  stopHeader : SourceBridge.functionHeader "at_body_stop" "is" tokens = some (SourceBridge.expectedTokens
    "(Text : String; Position : Literal_Position; Stop : Body_Stop) return Boolean")
  stopBody : Source.expressionBody "at_body_stop" tokens = some ((Predicate.Adapter.atStopExpr.render).drop 1).dropLast
  invalidHeader : SourceBridge.functionHeader "invalid_application" "is" tokens = some (SourceBridge.expectedTokens
    "(Value : Application_Scan) return Application_Scan")
  invalidBody : Source.expressionBody "invalid_application" tokens = some (SourceBridge.expectedTokens
    "Value with delta Scan => Invalid_Body (Value.Scan)")

end Silver.ScalarFunctions.Occurrence.Mixed.ApplicationTail
