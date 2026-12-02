module

public import Silver.ScalarOutputTextContracts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
open SourceBridge Compose ScalarReadEffects

/-! The expression scanner's source tree keeps every admission field and the
read effect together. Its selectors denote the same branches as `NativeText.step`;
the source does not evaluate an operand on a terminal or parenthesis-only step. -/

structure Frame where
  text : Source
  elaborating : Bool
  state : Scan
  atom : Atom

def Frame.opened (f : Frame) := fixedAfter f.text f.state.position "(" false
def Frame.joined (f : Frame) := fixedAfter f.text f.state.position "&" false
def Frame.closed (f : Frame) := fixedAfter f.text f.state.position ")" false

inductive Test | failed | complete | needs | opened | badAtom | joined | closed | outermost

def Test.eval (f : Frame) : Test → Bool
  | .failed => decide (f.state.position = 0)
  | .complete => f.state.complete
  | .needs => f.state.needOperand
  | .opened => decide (f.opened ≠ 0)
  | .badAtom => decide (f.atom.after = 0 ∨ f.atom.operands > maxExpressionOperands - f.state.operands ∨
      (f.elaborating = true ∧ f.state.dynamicCount = 0 ∧ f.atom.dynamicSeen = false ∧
        ((concatenatedFirst f.state.toExpressionState f.atom.toValueResult).isEmpty = true ∨
          (concatenatedLast f.state.toExpressionState f.atom.toValueResult).isEmpty = true)) ∨
      f.atom.staticLength > maxSourceLength - f.state.staticLength ∨
      f.atom.minimumLength > maxSourceLength - f.state.minimumLength)
  | .joined => decide (f.joined ≠ 0)
  | .closed => decide (f.closed ≠ 0 ∧ f.state.depth ≠ 0)
  | .outermost => decide (f.state.depth = 0)

def Test.render : Test → List String
  | .failed => expectedTokens "State.Position = 0"
  | .complete => expectedTokens "State.Complete"
  | .needs => expectedTokens "State.Need_Operand"
  | .opened => expectedTokens "Open_After /= 0"
  | .badAtom => expectedTokens "Atom.After = 0 or else Atom.Operands > Max_Expression_Operands - State.Operands or else (Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen and then (Scalars.Is_Empty (Concatenated_First (State, Atom)) or else Scalars.Is_Empty (Concatenated_Last (State, Atom)))) or else Atom.Static_Length > Max_Source_Length - State.Static_Length or else Atom.Minimum_Length > Max_Source_Length - State.Minimum_Length"
  | .joined => expectedTokens "Join_After /= 0"
  | .closed => expectedTokens "Close_After /= 0 and then State.Depth /= 0"
  | .outermost => expectedTokens "State.Depth = 0"

inductive Update | invalid | unchanged | opened | operand | join | closed | complete

def Update.action (f : Frame) : Update → Action
  | .invalid => .invalid | .unchanged => .unchanged | .opened => .opened f.opened
  | .operand => .operand | .join => .join f.joined | .closed => .closed f.closed | .complete => .complete

def Update.eval (f : Frame) (u : Update) : Scan :=
  let action := u.action f
  ⟨action.update f.elaborating f.state.toExpressionState f.atom.toValueResult,
    action.effect f.state.reads f.atom.reads⟩

def Update.render : Update → List String
  | .invalid => expectedTokens "Invalid_Expression_State"
  | .unchanged => expectedTokens "State"
  | .opened => expectedTokens "(State with delta Position => Open_After, Depth => State.Depth + 1)"
  | .operand => expectedTokens "(State with delta Position => Atom.After, Minimum_Length => State.Minimum_Length + Atom.Minimum_Length, Static_Length => State.Static_Length + Atom.Static_Length, Dynamic_Count => State.Dynamic_Count + (if Atom.Dynamic_Seen then 1 else 0), Operands => State.Operands + Atom.Operands, Reads => Scalar_Expressions.Union_Reads (State.Reads, Atom.Reads), First_Index => (if Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen then Concatenated_First (State, Atom) else Scalars.Singleton (1)), Last_Index => (if Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen then Concatenated_Last (State, Atom) else Scalars.Singleton (0)), Named_Seen => State.Named_Seen or else Atom.Nonliteral_Seen, Empty_Value => State.Empty_Value or else Atom.Empty_Value, Need_Operand => False)"
  | .join => expectedTokens "(State with delta Position => Join_After, Need_Operand => True)"
  | .closed => expectedTokens "(State with delta Position => Close_After, Depth => State.Depth - 1)"
  | .complete => expectedTokens "(State with delta Complete => True)"

inductive Tree
  | update (u : Update)
  | group (body : Tree)
  | choose (test : Test) (yes no : Tree)

def Tree.eval (f : Frame) : Tree → Scan
  | .update u => u.eval f
  | .group body => body.eval f
  | .choose test yes no => if test.eval f then yes.eval f else no.eval f

mutual
  def Tree.render : Tree → List String
    | .update u => u.render
    | .group body => ["("] ++ body.render ++ [")"]
    | .choose test yes no => ["if"] ++ test.render ++ ["then"] ++ yes.render ++ no.renderElse
  def Tree.renderElse : Tree → List String
    | .choose test yes no => ["elsif"] ++ test.render ++ ["then"] ++ yes.render ++ no.renderElse
    | body => ["else"] ++ body.render
end

def stepTree : Tree :=
  .choose .failed (.update .invalid) <| .choose .complete (.update .unchanged) <|
  .choose .needs (.group (.choose .opened (.update .opened) (.choose .badAtom (.update .invalid) (.update .operand)))) <|
  .choose .joined (.update .join) <| .choose .closed (.update .closed) <|
  .choose .outermost (.update .complete) (.update .invalid)

theorem step_tree (f : Frame) :
    stepTree.eval f =
      let action := choose f.text f.elaborating f.state.toExpressionState f.atom.toValueResult
      ⟨action.update f.elaborating f.state.toExpressionState f.atom.toValueResult,
        action.effect f.state.reads f.atom.reads⟩ := by
  simp only [stepTree, Tree.eval, Test.eval, Update.eval, Update.action, choose,
    Frame.opened, Frame.joined, Frame.closed, decide_eq_true_eq]
  repeat' first | rfl | split
  all_goals exfalso <;> grind

def operand (text : Source) (read : Nat → Atom) (state : Scan) : Atom :=
  if state.position = 0 ∨ state.complete = true ∨ state.needOperand = false ∨
      fixedAfter text state.position "(" false ≠ 0 then ⟨invalidValue, noReads⟩
  else read state.position

/-- The source guard on the physical operand call preserves all result fields,
including the watched-object bit and state-read mask, for arbitrary callbacks. -/
theorem physical_step (text : Source) (elaborating : Bool) (read : Nat → Atom) (state : Scan) :
    stepTree.eval ⟨text, elaborating, state, operand text read state⟩ = step text elaborating read state := by
  rw [step_tree]
  simp only [operand, step, choose]
  by_cases failed : state.position = 0
  · simp [*, Action.update, Action.effect]
  by_cases done : state.complete = true
  · simp [*, Action.update, Action.effect]
  have incomplete : state.complete = false := Bool.eq_false_iff.mpr done
  by_cases need : state.needOperand = true
  · by_cases opened : fixedAfter text state.position "(" false ≠ 0
    · simp [*, Action.update, Action.effect]
    · simp [*]
  have operator : state.needOperand = false := Bool.eq_false_iff.mpr need
  by_cases joined : fixedAfter text state.position "&" false ≠ 0
  · simp [*, Action.update, Action.effect]
  by_cases closed : fixedAfter text state.position ")" false ≠ 0 ∧ state.depth ≠ 0
  · simp [*, Action.update, Action.effect]
  by_cases outer : state.depth = 0
  · simp [*, Action.update, Action.effect]
  have noClose : fixedAfter text state.position ")" false = 0 := by
    apply Classical.byContradiction
    intro present
    exact closed ⟨present, outer⟩
  simp [*, Action.update, Action.effect]

def passed : List String := expectedTokens "Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating, Context_First, Facts, Declaration_Count, Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy"

def stepBody : List String := expectedTokens
  "declare Open_After : constant Literal_Position := Take_Token (Text, State.Position, Left_Parenthesis); Atom : constant Value_Result := (if State.Position = 0 or else State.Complete or else not State.Need_Operand or else Open_After /= 0 then Invalid_Value else Value_At (Text, State.Position, Names," ++
  passed ++ expectedTokens ")); Join_After : constant Literal_Position := Take_Token (Text, State.Position, Ampersand); Close_After : constant Literal_Position := Take_Token (Text, State.Position, Right_Parenthesis); begin (" ++ stepTree.render ++ [")"]

def resultTokens (state : String) : List String :=
  ["("] ++ List.intercalate [","] ((["after", "minimum_length", "static_length", "dynamic_count", "named_seen", "empty_value", "reads", "first_index", "last_index"]).map
    (fun field => [field, "=>", state, ".", if field = "after" then "position" else field])) ++ [")"]

def tailBody : List String := expectedTokens "if State.Position = 0 then Invalid_Expression elsif State.Complete then" ++
  resultTokens "state" ++ expectedTokens "else (declare Next : constant Expression_State := Expression_Step (Text, Names, State," ++
  passed ++ expectedTokens "); begin (if Next.Position = 0 then Invalid_Expression elsif Next.Complete then" ++ resultTokens "next" ++
  expectedTokens "else Expression_Tail (Text, Names, Next," ++ passed ++ expectedTokens ")))"

def formals : List String := expectedTokens
  "(Text : String; Names : Binding_Environment; State : Expression_State; Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment; Integer_Hidden : Boolean := False; Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Elaborating : Boolean := False; Context_First : Cursor := 1; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0; Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return"

structure Checked (tokens : List String) : Prop where
  stepHeader : functionHeader "expression_step" "is" tokens = some (formals ++ ["expression_state"])
  step : Source.expressionBody "expression_step" tokens = some stepBody
  tailHeader : functionHeader "expression_tail" "is" tokens = some (formals ++ ["expression_result"])
  tail : Source.expressionBody "expression_tail" tokens = some tailBody

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
