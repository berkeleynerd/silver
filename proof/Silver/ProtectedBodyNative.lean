module

public import Silver.ProtectedBodyCompletions
public import Silver.ApplicationPackageBodiesSourceShape
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame.Native
open Compose PackageBindings ApplicationPackageBodies ApplicationPackageNames
open SourceBridge (expectedTokens)

inductive Guard | missingIs | wrongObject | emptyState | stateCount | emptyRoutines | routineCount | completed

def Guard.test (text : Source) (info : Metadata) (name : NameSpan) (cursor : Nat) : Guard → Bool
  | .missingIs => decide (cursor = 0)
  | .wrongObject => !sameName (metadataText text) name info.protectedObject
  | .emptyState => decide (info.protectedStateCount = 0)
  | .stateCount => decide (info.protectedStateCount ≠ info.states.length)
  | .emptyRoutines => decide (info.protectedRoutineCount = 0)
  | .routineCount => decide (info.protectedRoutineCount > info.routines.length)
  | .completed => decide (info.completed ≠ 0)

def Guard.render : Guard → List String
  | .missingIs => expectedTokens "Inner.Position = 0"
  | .wrongObject => expectedTokens "not Packages.Same_Name (Text, (First, Last), Info.Protected_Object)"
  | .emptyState => expectedTokens "Info.Protected_State_Count = 0"
  | .stateCount => expectedTokens "Info.Protected_State_Count /= Info.State_Count"
  | .emptyRoutines => expectedTokens "Info.Protected_Routine_Count = 0"
  | .routineCount => expectedTokens "Info.Protected_Routine_Count > Info.Routine_Count"
  | .completed => expectedTokens "Info.Completed /= 0"

inductive Stage | memberNames | componentRows

def Stage.eval (text : Source) (saved : Metadata) (frame : ParserState) : Stage → Option ParserState
  | .memberNames => (BodyFrame.memberNames saved).foldlM (memberFrame text saved) frame
  | .componentRows => (BodyFrame.componentRows saved).foldlM (componentFrame text saved) frame

def Stage.render : Stage → List String
  | .memberNames => expectedTokens "for I in 1 .. Info.Protected_Routine_Count loop pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0); Name := Info.Routines (I).Spec_Name; if not Packages.Valid_Name (Text, Name) then Outer := Invalid_State; return; end if; Inner := Hide_Outer (Text, Inner, Info, Name); if Inner.Position = 0 then Outer := Invalid_State; return; end if; end loop;"
  | .componentRows => expectedTokens "for I in 1 .. Info.Protected_State_Count loop pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0); Cell := Info.States (I); if not Packages.Valid_Name (Text, Cell.Name) then Outer := Invalid_State; return; end if; Inner := Hide_Outer (Text, Inner, Info, Cell.Name); if Inner.Position = 0 then Outer := Invalid_State; return; end if; Append_Package_Formal (Inner, Cell.Name, (Cell.Type_Name, Cell.Type_Name.After, Cell.Kind, Cell.Declared_Bounds, Cell.Type_Identity), Procedures.Input_Output); if Inner.Position = 0 or else not Valid_State (Text, Inner) then Outer := Invalid_State; return; end if; end loop;"

structure Body where
  opening : String
  keyword : String
  guards : List Guard
  first : Stage
  second : Stage

def implementation : Body := ⟨"protected", "body", [.missingIs, .wrongObject, .emptyState, .stateCount, .emptyRoutines,
  .routineCount, .completed], .memberNames, .componentRows⟩

def literal (word : String) : List String := expectedTokens ("\"" ++ word ++ "\"")

/-- Fixed footer syntax is lexed in bounded command fragments. The full
original-source check verifies their assembled token sequence. -/
def footerTokens : List String := [
  "while Info.Completed < Info.Protected_Routine_Count loop pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0);",
  "pragma Loop_Variant (Increases => Info.Completed); Before := Inner.Position; Package_Completion_At (Text, Inner, Info); if Inner.Position <= Before then Outer := Invalid_State;",
  "return; end if; end loop; End_First := Skip_At (Text, Take_Token (Text, Inner.Position, End_Keyword)); End_After := Name_After (Text, End_First);",
  "Info.Protected_Body_End := (End_First, End_After); Before := Take_Token (Text, End_After, Semicolon);",
  "if Before <= Outer.Position or else not Packages.Same_Name (Text, Info.Protected_Object, Info.Protected_Body_End) then Outer := Invalid_State; else Outer.Position := Before;",
  "end if; end Protected_Body_At;"
].flatMap expectedTokens

def Body.render (body : Body) : List String :=
  expectedTokens "First : constant Literal_Position := Skip_At (Text, Package_Word (Text, Package_Word (Text, Outer.Position," ++
  literal body.opening ++ [")", ","] ++ literal body.keyword ++
  expectedTokens ")); Last : constant Literal_Position := Name_After (Text, First); Inner : Parser_State := (Outer with delta Position => Take_Token (Text, Last, Is_Keyword)); Name : Packages.Name_Span; Cell : Packages.State_Declaration; Before, End_First, End_After : Literal_Position; begin if" ++
  ((body.guards.map Guard.render).intersperse ["or", "else"]).flatten ++
  expectedTokens "then Outer := Invalid_State; return; end if; Info.Protected_Body_Name := (First, Last);" ++
  body.first.render ++ body.second.render ++
  footerTokens

def Body.entry (body : Body) (text : Source) (outer : ParserState) (info : Metadata) : Metadata × Option ParserState :=
  let first := skipAt text (packageWord text (packageWord text outer.position body.opening) body.keyword)
  let name : NameSpan := ⟨first, nameAfter text first⟩
  let cursor := tokenAfter text name.after (.word "is")
  if body.guards.any (Guard.test text info name cursor) then (info, none) else
    let saved := {info with protectedBodyName := name}
    (saved, (body.first.eval text saved {outer with position := cursor}).bind (fun hidden => body.second.eval text saved hidden))

theorem entry_equation (text : Source) (outer : ParserState) (info : Metadata) :
    implementation.entry text outer info = BodyFrame.enter text outer info := by
  simp only [Body.entry, BodyFrame.enter, BodyFrame.headerName, implementation, List.any_cons, List.any_nil,
    Guard.test, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Stage.eval]
  split
  · rename_i rejected
    exact (ite_eq_left rejected).symm
  · rename_i accepted
    exact (ite_eq_right accepted).symm

def Body.eval (body : Body) (step : Step) (text : Source)
    (outer : ParserState) (info : Metadata) : CompletionResult :=
  match body.entry text outer info with
  | (saved, none) => completionFailed saved
  | (saved, some frame) =>
    let next := complete step text (saved.protectedRoutineCount - saved.completed) frame saved
    if next.globals.position = 0 then next else finish text outer next

theorem body_equation (step : Step) (text : Source) (outer : ParserState) (info : Metadata) :
    implementation.eval step text outer info = BodyFrame.readBody step text outer info := by
  unfold Body.eval BodyFrame.readBody BodyFrame.readBodyWith
  rw [entry_equation]
  cases entered : enter text outer info with
  | mk saved frame => cases frame <;> rfl

def header := expectedTokens "(Text : String; Outer : in out Parser_State; Info : in out Packages.Metadata) with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text, Outer), Post => Valid_State (Text, Outer) and then (Outer.Position = 0 or else Outer.Position > Outer.Position'Old)"

structure Checked (tokens : List String) : Prop where
  declaration : SourceBridge.procedureHeader "protected_body_at" "is" tokens = some header
  body : ApplicationPackageBodies.SourceChecks.ordinaryProcedure "protected_body_at" tokens = some implementation.render

end Silver.Packages.ProtectedObjects.BodyFrame.Native
