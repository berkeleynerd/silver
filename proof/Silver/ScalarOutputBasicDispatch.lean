module

public import Silver.ScalarOutputAssignmentReadings
public import Silver.PredicateBasicExpressions

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Basic
open Predicate PackageBindings ApplicationPackages SourceBridge
open ScalarReadEffects

def readMask (value : String) : List String :=
  expectedTokens "Result.Reads := Packages.Union (Result.Reads," ++ [value] ++ expectedTokens ".Reads.State_Reads);"

def readString := expectedTokens "Value := Read_String_In_Flow (Text, Context, Result.Position, Result.Facts, Catalog => Catalog);"

def outputTokens (op : Names.Operation) : List String :=
  (BasicNative.Update.operation op).render ++ (BasicNative.Update.token (.symbol "(")).render ++
  BasicNative.Update.association.render ++ readString ++
  (BasicNative.guard (.orElse (.orElse .zeroValue .invalidInput) .notFits)).render ++ readMask "value" ++
  BasicNative.Update.valueAfter.render ++ (BasicNative.Update.token (.symbol ")")).render ++ BasicNative.Update.output.render

def readCharacter : List String :=
  expectedTokens "Character_Value := Character_At (Text, Result.Position, Context.Names, Context.Scalar_Names, Context.Array_Names, Elaborating => Context.Elaborating, Facts => Result.Facts, Declaration_Count => Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog);" ++
  (BasicNative.guard .zeroCharacter).render ++ readMask "character_value" ++ BasicNative.Update.characterAfter.render

def procedureOrStringTokens : List String :=
  expectedTokens "if Allow_Procedure_Calls then Head := Resolve_Procedure (Text, Context, Catalog, Procedure_Catalog, Result.Position); if Head.Origin /= No_Procedure then Result := Procedure_Call (Text, Context, Result, Catalog, Procedure_Catalog, Head);" ++
  (BasicNative.Update.token (.symbol ";")).render ++
  expectedTokens "return (if Result.Position > Scan.Position then Result else Invalid_Body (Scan)); end if; end if;" ++
  (BasicNative.guard .pure).render ++ BasicNative.Command.target.render ++ BasicNative.Update.statePosition.render ++
  BasicNative.Update.stateTarget.render ++ (BasicNative.guard .zeroTarget).render ++
  ["if"] ++ BasicNative.Test.characterTarget.render ++ ["then"] ++ (BasicNative.Update.token (.symbol ":=")).render ++
  readCharacter ++ ["elsif"] ++ (BasicNative.Test.present (.symbol "(")).render ++ ["then"] ++
  expectedTokens "Character_Value := Indexed_At (Text, Scan.Position, Context.Names, Context.Scalar_Names, Context.Array_Names, Array_Bindings.Empty_Values, Context.Elaborating, True, Context.Context_First, Result.Facts, Context.Declaration_Count, Context, Catalog);" ++
  readMask "character_value" ++ BasicNative.Update.characterAfter.render ++ (BasicNative.Update.token (.symbol ":=")).render ++
  readCharacter ++ ["else"] ++ (BasicNative.Update.token (.symbol ":=")).render ++ readString ++
  (BasicNative.guard (.orElse (.orElse .zeroValue .notFits) .notSameLength)).render ++ readMask "value" ++
  BasicNative.Update.valueAfter.render ++ ["end", "if", ";"] ++ BasicNative.Update.assigned.render

def actionTokens : BasicKind → List String
  | .null => (BasicNative.Update.token (.word "null")).render
  | .output => outputTokens .output
  | .put => outputTokens .partialOutput
  | .reject => BasicNative.rejectCommands.render
  | .scalarAssignment => expectedTokens "Result := Scalar_Assignment_Body (Text, Context, Result, Catalog);"
  | .booleanAssignment => expectedTokens "Result := Boolean_Assignment_Body (Text, Context, Result, Catalog);"
  | .arrayAssignment => expectedTokens "Result := Array_Assignment_Body (Text, Context, Result, Catalog);"
  | .booleanArrayAssignment => expectedTokens "Result := Boolean_Array_Assignment_Body (Text, Context, Result, Catalog);"
  | .assignment => procedureOrStringTokens

inductive Dispatch
  | action (kind : BasicKind)
  | choose (test : BasicNative.Test) (yes no : Dispatch)

mutual
  def Dispatch.render : Dispatch → List String
    | .action kind => actionTokens kind
    | .choose test yes no => ["if"] ++ test.render ++ ["then"] ++ yes.render ++ no.renderElse ++ ["end", "if", ";"]
  def Dispatch.renderElse : Dispatch → List String
    | .choose test yes no => ["elsif"] ++ test.render ++ ["then"] ++ yes.render ++ no.renderElse
    | .action kind => ["else"] ++ actionTokens kind
end

def Dispatch.select (tests : BasicNative.Test → Bool) : Dispatch → BasicKind
  | .action kind => kind
  | .choose test yes no => if tests test then yes.select tests else no.select tests

def dispatch : Dispatch :=
  .choose (.present (.word "null")) (.action .null) <|
  .choose (.andThen .impure (.operation .output)) (.action .output) <|
  .choose (.andThen .impure (.operation .partialOutput)) (.action .put) <|
  .choose (.andThen .hasArguments (.operation .reject)) (.action .reject) <|
  .choose .scalarTarget (.action .scalarAssignment) <|
  .choose (.andThen .impure .arrayTarget) (.choose .booleanArrayTarget (.action .booleanArrayAssignment) (.action .arrayAssignment)) <|
  .choose .booleanTarget (.action .booleanAssignment) (.action .assignment)

def basicBodyTokens : List String :=
  expectedTokens "Result : Body_Scan (Scan.Count) := Scan; Value : Expression_Result; Target : String_Target_Result; Character_Value : Value_Result; Head : Procedure_Head; begin" ++
  (BasicNative.guard .zeroResult).render ++ dispatch.render ++ (BasicNative.Update.token (.symbol ";")).render ++
  (BasicNative.guard .nonadvancing).render ++ BasicNative.Command.returnResult.render ++ expectedTokens "end Basic_Body;"

inductive ApplicationAction | basic

def ApplicationAction.render : ApplicationAction → List String
  | .basic => expectedTokens "Result.Scan := Basic_Body (Text, Context, Input.Scan, Catalog, Procedure_Catalog, Input.Allow_Procedure_Calls);"

def applicationBodyTokens :=
  expectedTokens "Result : Application_Scan (Input.Count) := Input; begin" ++ ApplicationAction.basic.render ++
    expectedTokens "return Result; end Application_Basic;"

def ApplicationAction.run (runBody : Source → ParseContext → ApplicationScan → Visibility.Catalog →
    ProcedureBindings.Metadata → Bool → ApplicationScan) (text : Source) (ctx : ParseContext)
    (input : ApplicationScan) (catalog : Visibility.Catalog) (procedures : ProcedureBindings.Metadata) :
    ApplicationAction → ApplicationScan
  | .basic =>
    let body := runBody text ctx input catalog procedures input.allowProcedureCalls
    {input with scan := body.scan, reads := body.reads, writes := body.writes}

structure Checked (tokens : List String) : Prop where
  basic_header : functionHeader "basic_body" "is" tokens = some (expectedTokens
    "(Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata; Allow_Procedure_Calls : Boolean := True) return Body_Scan")
  basic_body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "basic_body" tokens = some basicBodyTokens
  application_header : functionHeader "application_basic" "is" tokens = some (expectedTokens
    "(Text : String; Context : Body_Context; Input : Application_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Application_Scan with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan) and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Procedure_Catalog), Post => Application_Basic'Result.Count = Input.Count and then Application_Basic'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls and then Valid_Body (Text, Context, Application_Basic'Result.Scan) and then (Application_Basic'Result.Scan.Position = 0 or else Application_Basic'Result.Scan.Position > Input.Scan.Position)")
  application_body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "application_basic" tokens = some applicationBodyTokens

theorem selected_kind (text : Source) (ctx : Predicate.Native.Context) (scan : BodyScan) :
    dispatch.select (BasicNative.Test.eval BasicNative.modelPrimitives {text, context := ctx, scan}) =
      basicKind text ctx.model scan := by
  simp only [dispatch, Dispatch.select, BasicNative.Test.eval, BasicNative.modelPrimitives, basicKind,
    decide_eq_true_eq, Predicate.Native.Context.model]
  rfl

def invalid (input : ApplicationScan) : ApplicationScan :=
  {input with scan := invalidBody input.scan, reads := emptyStateSet, writes := emptyStateSet}

def finish (text : Source) (input raw : ApplicationScan) : ApplicationScan :=
  let terminated := {raw with scan := bodyToken text raw.scan (.symbol ";")}
  if terminated.scan.position ≤ input.scan.position then invalid input else terminated

/-- All ordinary arms take the same terminating semicolon. A successful
procedure statement consumes its own terminator and returns early. -/
inductive Outcome | ordinary (scan : ApplicationScan) | returned (scan : ApplicationScan)

def dispatchBody {text : Source} (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (readers : Assignments.Native.Readers text) (input : ApplicationScan) (other : BasicKind → Outcome) : ApplicationScan :=
  if input.scan.position = 0 then invalid input else
    let selected := dispatch.select (BasicNative.Test.eval BasicNative.modelPrimitives {text, context := ctx, scan := input.scan})
    let arm : Outcome := match selected with
      | .scalarAssignment => .ordinary ((Assignments.Native.implementation .integer).execute readers ctx.model catalog input)
      | .booleanAssignment => .ordinary ((Assignments.Native.implementation .boolean).execute readers ctx.model catalog input)
      | remaining => other remaining
    match arm with
    | .ordinary scan => finish text input scan
    | .returned scan => scan

def assignmentKind : Assignments.Rhs → BasicKind
  | .integer _ => .scalarAssignment
  | .boolean _ => .booleanAssignment

theorem original_dispatch {file : OriginalFile} {ctx : Predicate.Native.Context} {catalog model bodies lengths}
    {input : ApplicationScan} {rhs : Assignments.Rhs} (present : input.scan.position ≠ 0)
    (selected : basicKind file.prefixBytes ctx.model input.scan = assignmentKind rhs)
    (bounded : scalarAssignmentStart file.prefixBytes input.scan ≤ file.prefixBytes.length + 1)
    (source : Assignments.At file ctx.model
      (reachedSource file ctx.model catalog ⟨0, 0⟩ (model ctx.model) (bodies catalog) (lengths ctx.model))
      (model ctx.model) (bodies catalog) input.scan rhs) (other : BasicKind → Outcome) :
    dispatchBody ctx catalog (Assignments.Native.originalReaders file model bodies lengths) input other =
      finish file.prefixBytes input (rhs.finish file.prefixBytes ctx.model catalog input) := by
  have assigned := Assignments.Native.original_assignment bounded source
  cases rhs <;> simp only [dispatchBody, present, ↓reduceIte, selected_kind, selected, assignmentKind,
    Assignments.Native.RhsSourceKind] at assigned ⊢ <;> rw [assigned]

end Silver.ScalarFunctions.Occurrence.Mixed.Basic
