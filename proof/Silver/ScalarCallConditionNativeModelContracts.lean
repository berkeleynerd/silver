module

public import Silver.ScalarCallConditionNativeSlots
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.ModelContracts
open Silver.SourceBridge Workers

/-! The physical ghost functions retain the same catalog, policy, immutable
array cells and discriminated flows as their executable workers. These source
checks complement the interpreted body equations and `Workers.Refinement`;
source equality does not replace complete native verification of the contracts. -/

def header : List String := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Condition_Result"

def rank : Stage → String
  | .primary => "35" | .booleanFactor => "36" | .booleanRelation => "37"
  | .relation => "38" | .condition => "41"

def result (stage : Stage) : List String := [stage.model, "'", "result"]

def specification (stage : Stage) : List String :=
  header ++ expectedTokens
    "with Ghost => Static, Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1" ++
  catalogPre ++ expectedTokens "and then Valid_Flow (Context, Facts), Post => (Runtime =>" ++
  result stage ++ expectedTokens ".Count = Facts.Count and then Valid_Condition (Context," ++
  result stage ++ expectedTokens ") and then (" ++ result stage ++ expectedTokens ".After = 0 or else" ++
  result stage ++ expectedTokens ".After in Position + 1 .. Text'Last + 1), Static => Valid_Result_Reads (Catalog, Policy.Watch," ++
  result stage ++ expectedTokens ".After," ++ result stage ++ expectedTokens
    ".Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases =>" ++ [rank stage, ")"]

def tailHeader : List String := expectedTokens
  "(Text : String; Context : Body_Context; Result : Condition_Result; Operator : Chain_Kind; Chained : Boolean; Incoming : Scalar_Flow; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Original_Start : Literal_Position; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Condition_Result"

def tailSpecification : List String := tailHeader ++ expectedTokens
  "with Ghost => Static, Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Result.After <= Text'Last + 1" ++
  catalogPre ++ expectedTokens
  "and then Valid_Condition (Context, Result) and then Operator /= No_Chain and then Valid_Flow (Context, Incoming) and then Incoming.Count = Result.Count and then Original_Start <= Text'Last + 1, Post => (Runtime => Condition_Tail'Result.Count = Result.Count and then Valid_Condition (Context, Condition_Tail'Result) and then (Condition_Tail'Result.After = 0 or else Condition_Tail'Result.After in Result.After .. Text'Last + 1), Static => (if Valid_Read_Effect (Catalog, Policy.Watch, Result.Reads) then Valid_Result_Reads (Catalog, Policy.Watch, Condition_Tail'Result.After, Condition_Tail'Result.Reads))), Subprogram_Variant => (Decreases => (Text'Last + 1) - Result.After, Decreases => 39)"

structure Checked (tokens : List String) : Prop where
  specification : ∀ stage : Stage, functionHeader stage.model ";" tokens = some (specification stage)
  implementation : ∀ stage : Stage, functionHeader stage.model "is" tokens = some header
  tailSpecification : functionHeader "condition_tail" ";" tokens = some tailSpecification
  tailImplementation : functionHeader "condition_tail" "is" tokens = some tailHeader

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.ModelContracts
