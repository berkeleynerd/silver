module

public import Silver.ScalarOutputTextWorkerSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
open SourceBridge Compose

def workerDomain : List String := expectedTokens
  "Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Context_First <= Text'Last + 1 and then Valid_Names (Text, Names) and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After) and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names) and then Array_Bindings.Valid_Metadata (Text, Arrays) and then Valid_Expression_State (Text, State), Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count) and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names))"

def stepSpecification : List String := formals ++ expectedTokens "Expression_State with Global => null," ++ workerDomain ++ expectedTokens
  ", Post => (Runtime => Valid_Expression_State (Text, Expression_Step'Result) and then (Expression_Step'Result.Position = 0 or else Expression_Step'Result.Complete or else Expression_Step'Result.Position > State.Position), Static => (if Valid_Read_Effect (Catalog, Policy.Watch, State.Reads) then Valid_Result_Reads (Catalog, Policy.Watch, Expression_Step'Result.Position, Expression_Step'Result.Reads))), Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position, Decreases => 25)"

def tailSpecification : List String := formals ++ expectedTokens "Expression_Result with Ghost => Static, Global => null," ++ workerDomain ++ expectedTokens
  ", Post => (Runtime => Expression_Tail'Result.After = 0 or else Expression_Tail'Result.After in State.Position .. Text'Last + 1, Static => (if State.Position = 0 then Expression_Tail'Result = Invalid_Expression elsif State.Complete then Expression_Tail'Result =" ++ resultTokens "state" ++ expectedTokens
  ") and then (if Valid_Read_Effect (Catalog, Policy.Watch, State.Reads) then Valid_Result_Reads (Catalog, Policy.Watch, Expression_Tail'Result.After, Expression_Tail'Result.Reads))), Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position, Decreases => 26)"

def expressionHeader : List String := ValueAtom.header.dropLast ++ ["expression_result"]

def seedTokens : List String := expectedTokens
  "(Position => Position, Minimum_Length => 0, Static_Length => 0, Dynamic_Count => 0, Operands => 0, Depth => 0, Named_Seen => False, Need_Operand => True, Complete => False, Empty_Value => False, Reads => Scalar_Expressions.No_Reads, First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (0))"

def expressionSpecification : List String := expressionHeader ++
  -- The expression and value readers share the same input domain, but the
  -- executable expression's postcondition is an equality with the ghost tail.
  (Contracts.domain true).takeWhile (· != "post") ++ expectedTokens
  "Post => (Static => (Expression_At'Result.After = 0 or else Expression_At'Result.After in Position + 1 .. Text'Last + 1) and then (Expression_At'Result = Expression_Tail (Text, Names," ++
  seedTokens ++ [","] ++ passed ++ expectedTokens
  ")) and then Valid_Result_Reads (Catalog, Policy.Watch, Expression_At'Result.After, Expression_At'Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 27)"

structure ContractChecked (tokens : List String) : Prop where
  workers : Checked tokens
  stepDeclaration : functionHeader "expression_step" ";" tokens = some stepSpecification
  tailDeclaration : functionHeader "expression_tail" ";" tokens = some tailSpecification
  expressionDeclaration : functionHeader "expression_at" ";" tokens = some expressionSpecification
  expressionImplementation : functionHeader "expression_at" "is" tokens = some expressionHeader

/-- The runtime postcondition of Expression_Step supplies the cursor progress
and Valid_Expression_State bounds its successor by the end of the input. -/
theorem step_rank (text : Source) (state next : Scan) (bounded : next.position ≤ text.length + 1)
    (progress : next.position = 0 ∨ next.complete = true ∨ state.position < next.position)
    (running : next.position ≠ 0) (unfinished : next.complete = false) :
    text.length + 1 - next.position < text.length + 1 - state.position := by
  rcases progress with stopped | finished | advanced
  · exact (running stopped).elim
  · simp [unfinished] at finished
  · omega

/-- The ghost tail follows the same terminal cases as the checked native
contract. Only a nonterminal successor consumes the advancing cursor premise. -/
theorem tail_unfold (text : Source) (elaborating : Bool) (read : Nat → Atom) (state : Scan)
    (advancing : let next := step text elaborating read state
      next.position ≠ 0 → next.complete = false →
        text.length + 1 - next.position < text.length + 1 - state.position) :
    tail text elaborating read state =
      if state.position = 0 then invalid else if state.complete then state.result else
        let next := step text elaborating read state
        if next.position = 0 then invalid else if next.complete then next.result
        else tail text elaborating read next := by
  rw [tail]
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  next running notDone =>
    exact dite_eq_left (advancing running (Bool.eq_false_iff.mpr notDone))

/-- On the native step contract's domain, the ghost tail follows the source
recursion in every nonterminal branch. -/
theorem tail_unfold_of_progress (text : Source) (elaborating : Bool) (read : Nat → Atom) (state : Scan)
    (bounded : (step text elaborating read state).position ≤ text.length + 1)
    (progress : let next := step text elaborating read state
      next.position = 0 ∨ next.complete = true ∨ state.position < next.position) :
    tail text elaborating read state =
      if state.position = 0 then invalid else if state.complete then state.result else
        let next := step text elaborating read state
        if next.position = 0 then invalid else if next.complete then next.result
        else tail text elaborating read next :=
  tail_unfold text elaborating read state (step_rank text state _ bounded progress)

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
