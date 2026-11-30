module

public import Silver.ScalarOutputIntegerGroups
public import Silver.ScalarOutputReaderSource

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.GroupSource
open Precedence SourceBridge

inductive Name | value | closed | product | next | inner
  deriving DecidableEq

def Name.text : Name → String
  | .value => "value" | .closed => "closed" | .product => "term" | .next => "next" | .inner => "inner"

structure State where
  position : Nat
  additional : Nat
  hasOuter : Bool
  opens : OpeningRun
  result : Name → FullResult

def State.store (s : State) (name : Name) (v : FullResult) : State :=
  {s with result := fun key => if key = name then v else s.result key}

/-- Each call inherits the same names, masks, arrays, flow, catalogue and
watch. The rendering records their exact positional or named associations. -/
structure Calls (Frame : Type) where
  close : Source → FullResult → FullResult
  openings : Source → Nat → OpeningRun
  integer : Frame → Source → Nat → Bool → FullResult
  tail : Frame → Source → FullResult → Level → FullResult
  step : Frame → Source → FullResult → Bool → FullResult
  tailModel : Frame → Source → FullResult → Nat → FullResult
  closedGroups : Frame → Source → FullResult → Nat → FullResult

inductive Test
  | empty (name : Name)
  | lastGroup
  | noOuter
  | either (left right : Test)

def Test.render : Test → List String
  | .empty name => [name.text, ".", "after", "=", "0"]
  | .lastGroup => ["additional", "=", "0"]
  | .noOuter => ["not", "has_outer"]
  | .either left right => left.render ++ ["or", "else"] ++ right.render

def Test.eval (s : State) : Test → Bool
  | .empty name => decide ((s.result name).after = 0)
  | .lastGroup => decide (s.additional = 0)
  | .noOuter => !s.hasOuter
  | .either left right => left.eval s || right.eval s

inductive Expr
  | invalid
  | localVar (name : Name)
  | close (name : Name)
  | tail (name : Name) (level : Level)
  | step (name : Name)
  | tailModel (name : Name)
  | signedInner
  | closedGroups (name : Name)
  | choose (test : Test) (yes no : Expr)
  | elseIf (test : Test) (yes no : Expr)
  | group (body : Expr)
  | bind (name : Name) (rhs body : Expr)
  | openingBlock (rhs body : Expr)

def resumeArguments (name : String) (v : Name) (extra : List String) : List String :=
  [name, "(", "text", ",", v.text, ","] ++ extra ++ passedNames ++ passedFrame ++ [")"]

def resultDeclaration (name : Name) : List String :=
  [name.text, ":", "constant", "scalar_expressions", ".", "expression_result", ":="]

def Expr.elseTokens : Expr → List String
  | .elseIf .. => [] | _ => ["else"]

def Expr.render : Expr → List String
  | .invalid => ["scalar_expressions", ".", "invalid"]
  | .localVar n => [n.text]
  | .close v => ["scalar_expressions", ".", "close_result", "(", "text", ",", v.text, ")"]
  | .tail v level => resumeArguments "read_tail" v (LevelTerm.constant level).render
  | .step v => resumeArguments "group_step" v ["additional", ">", "0"]
  | .tailModel v => resumeArguments "group_tail_model" v ["additional", "-", "1"]
  | .signedInner => ["read_integer_expression", "(", "text", ",", "opens", ".", "position"] ++
      passedNames ++ [",", "true"] ++ passedFrame ++ [")"]
  | .closedGroups v => resumeArguments "read_closed_groups" v ["opens", ".", "additional"]
  | .choose t y n => ["if"] ++ t.render ++ ["then"] ++ y.render ++ n.elseTokens ++ n.render
  | .elseIf t y n => ["elsif"] ++ t.render ++ ["then"] ++ y.render ++ n.elseTokens ++ n.render
  | .group body => ["("] ++ body.render ++ [")"]
  | .bind n rhs body => ["declare"] ++ resultDeclaration n ++ rhs.render ++ [";", "begin", "("] ++ body.render ++ [")"]
  | .openingBlock rhs body => expectedTokens "declare Opens : constant Scalar_Expressions.Opening_Run := Scalar_Expressions.Read_Openings (Text, Position);" ++
      resultDeclaration .inner ++ rhs.render ++ [";", "begin", "("] ++ body.render ++ [")"]

def Expr.eval (calls : Calls Frame) (frame : Frame) (text : Source) (s : State) : Expr → FullResult
  | .invalid => fullInvalid
  | .localVar n => s.result n
  | .close n => calls.close text (s.result n)
  | .tail n level => calls.tail frame text (s.result n) level
  | .step n => calls.step frame text (s.result n) (decide (s.additional > 0))
  | .tailModel n => calls.tailModel frame text (s.result n) (s.additional - 1)
  | .signedInner => calls.integer frame text s.opens.position true
  | .closedGroups n => calls.closedGroups frame text (s.result n) s.opens.additional
  | .choose test yes no | .elseIf test yes no => if test.eval s then yes.eval calls frame text s else no.eval calls frame text s
  | .group body => body.eval calls frame text s
  | .bind n rhs body => body.eval calls frame text (s.store n (rhs.eval calls frame text s))
  | .openingBlock rhs body =>
      let next := {s with opens := calls.openings text s.position}
      body.eval calls frame text (next.store .inner (rhs.eval calls frame text next))

def stepBody : Expr :=
  .bind .closed (.close .value) <|
    .choose (.either (.empty .value) (.empty .closed)) .invalid <|
      .elseIf .noOuter (.localVar .closed) <| .group <|
        .bind .product (.tail .closed .multiplying) <|
          .choose (.empty .product) .invalid (.tail .product .adding)

def tailBody : Expr :=
  .bind .next (.step .value) <|
    .choose (.either .lastGroup (.empty .next)) (.localVar .next) (.tailModel .next)

def groupBody : Expr :=
  .openingBlock .signedInner <|
    .choose (.empty .inner) .invalid (.closedGroups .inner)

section Meaning
variable (calls : Calls Frame) (f : Frame) (text : Source) (s : State)

theorem step_denotation :
    stepBody.eval calls f text s =
      let value := s.result .value
      let closed := calls.close text value
      if value.after = 0 ∨ closed.after = 0 then fullInvalid
      else if !s.hasOuter then closed
      else
        let product := calls.tail f text closed .multiplying
        if product.after = 0 then fullInvalid else calls.tail f text product .adding := by
  simp [stepBody, Expr.eval, Test.eval, State.store]

theorem tail_denotation :
    tailBody.eval calls f text s =
      let next := calls.step f text (s.result .value) (decide (s.additional > 0))
      if s.additional = 0 ∨ next.after = 0 then next else calls.tailModel f text next (s.additional - 1) := by
  simp [tailBody, Expr.eval, Test.eval, State.store]

theorem group_denotation :
    groupBody.eval calls f text s =
      let run := calls.openings text s.position
      let inner := calls.integer f text run.position true
      if inner.after = 0 then fullInvalid else calls.closedGroups f text inner run.additional := by
  simp [groupBody, Expr.eval, Test.eval, State.store]

/-- The ghost recurrence consumes one closing delimiter and resumes both
operator levels only when the closed primary belongs to an outer group. -/
theorem step_model (factor term : Nat → FullResult)
    (closed : calls.close text (s.result .value) = fullCloseResult text (s.result .value))
    (tails : ∀ v level, calls.tail f text v level = tail text level (if level = .multiplying then factor else term) v) :
    stepBody.eval calls f text s = groupStep text factor term (s.result .value) s.hasOuter := by
  rw [step_denotation]
  dsimp only
  rw [closed]
  simp [tails, groupStep]

theorem tail_model (factor term : Nat → FullResult)
    (step : ∀ outer, calls.step f text (s.result .value) outer = groupStep text factor term (s.result .value) outer)
    (next : ∀ v n, n < s.additional → calls.tailModel f text v n = groupTail text factor term n v) :
    tailBody.eval calls f text s = groupTail text factor term s.additional (s.result .value) := by
  rw [tail_denotation, step]
  cases count : s.additional with
  | zero => simp [groupTail]
  | succ n =>
      simp only [Nat.zero_lt_succ, decide_true, Nat.succ_ne_zero, false_or, Nat.add_one_sub_one, groupTail]
      split
      · rfl
      · exact next _ n (by omega)

theorem group_model (factor term : Nat → FullResult) (bound : s.position ≤ text.length + 1)
    (scanned : calls.openings text s.position = openings text s.position 0 bound)
    (closed : ∀ v n, calls.closedGroups f text v n = groupTail text factor term n v) :
    groupBody.eval calls f text s = group text factor term (fun q => calls.integer f text q true) s.position bound := by
  rw [group_denotation, scanned]
  simp only [closed, group]

end Meaning

inductive Helper | step | tail | group
  deriving DecidableEq

def Helper.name : Helper → String
  | .step => "group_step" | .tail => "group_tail_model" | .group => "read_group"

def Helper.body : Helper → Expr
  | .step => stepBody | .tail => tailBody | .group => groupBody

def Helper.header (h : Helper) : List String :=
  (match h with
  | .step => expectedTokens "(Text : String; Value : Scalar_Expressions.Expression_Result; Has_Outer : Boolean; Names : Scalar_Expressions.Environment;"
  | .tail => expectedTokens "(Text : String; Value : Scalar_Expressions.Expression_Result; Additional : Natural; Names : Scalar_Expressions.Environment;"
  | .group => expectedTokens "(Text : String; Position : Cursor; Names : Scalar_Expressions.Environment;") ++
    tableFormals ++ executionFormals true

structure Checked (tokens : List String) : Prop where
  header : ∀ helper : Helper, functionHeader helper.name "is" tokens = some helper.header
  implementation : ∀ helper : Helper, qualifiedExpressionBody helper.name tokens = some helper.body.render

end Silver.ScalarExpression.Native.OutputReader.GroupSource
