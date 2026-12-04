module

public import Silver.ScalarCallConditionNativeIntegerContracts
public import Silver.ScalarOutputArrayAtom
public import Silver.ScalarOutputSignedSource
public import Silver.ScalarOutputBinaryAfter

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.Contracts
open Silver.SourceBridge

inductive PositionHelper | arrayAtom | atom | group | primary | factor | term | signed | expression
  deriving DecidableEq, Repr

def PositionHelper.name : PositionHelper → String
  | .arrayAtom => "read_array_atom"
  | .atom => "read_atom"
  | .group => GroupSource.Helper.group.name
  | .primary => Helper.primary.name
  | .factor => Helper.factor.name
  | .term => Helper.term.name
  | .signed => "read_signed_term"
  | .expression => Helper.expression.name

def PositionHelper.signature : PositionHelper → List String
  | .arrayAtom => ArrayAtom.header
  | .atom => AtomSource.header
  | .group => GroupSource.Helper.group.header
  | .primary => Helper.primary.header
  | .factor => Helper.factor.header
  | .term => Helper.term.header
  | .signed => SignedSource.header
  | .expression => Helper.expression.header

def PositionHelper.rank : PositionHelper → Nat
  | .arrayAtom | .atom => 15
  | .primary => 16
  | .factor => 17
  | .term => 18
  | .signed => 19
  | .expression => 20
  | .group => 21

/-- The runtime contract and the ghost table agreement share the same frame.
Only Read_Array_Atom adds a target bound. The public Integer entry spells the
array library with its original full name. -/
def inputs (cursor : String) (publicName target : Bool) : List String :=
  expectedTokens "Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then" ++
  expectedTokens cursor ++ expectedTokens "<= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog) and then Scalar_Expressions.Valid_Environment (Text, Names) and then Valid_Name_State (Text, Mask_First, Mask_After) and then" ++
  [if publicName then "silver_array_bindings" else "array_bindings"] ++ expectedTokens ".Valid_Metadata (Text, Arrays)" ++
  (if target then expectedTokens "and then Target <= Arrays.Count" else []) ++
  expectedTokens ", Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count))"

def variant (cursor : String) (rank : Nat) : List String :=
  expectedTokens ", Subprogram_Variant => (Decreases => (Text'Last + 1) -" ++ expectedTokens cursor ++
    expectedTokens ", Decreases =>" ++ [toString rank, ")"]

def validOutput (value : List String) : List String :=
  expectedTokens "Valid_Result_Reads (Catalog, Watch," ++ value ++ expectedTokens ".After," ++ value ++ expectedTokens ".Reads)"

def PositionHelper.specification (h : PositionHelper) : List String :=
  let value := [h.name] ++ expectedTokens "'Result"
  h.signature ++ expectedTokens "with Global => null," ++ inputs "Position" (h == .expression) (h == .arrayAtom) ++
    expectedTokens ", Post => (Runtime =>" ++ value ++ expectedTokens ".After = 0 or else (" ++ value ++
    expectedTokens ".After in Position + 1 .. Text'Last + 1 and then" ++ value ++ expectedTokens ".Operands > 0), Static =>" ++
    validOutput value ++ [")"] ++ variant "Position" h.rank

inductive ValueHelper | fold | tail | groupStep | groupTail
  deriving DecidableEq, Repr

def ValueHelper.name : ValueHelper → String
  | .fold => Helper.fold.name
  | .tail => Helper.tailModel.name
  | .groupStep => GroupSource.Helper.step.name
  | .groupTail => GroupSource.Helper.tail.name

def ValueHelper.signature : ValueHelper → List String
  | .fold => Helper.fold.header
  | .tail => Helper.tailModel.header
  | .groupStep => GroupSource.Helper.step.header
  | .groupTail => GroupSource.Helper.tail.header

def ValueHelper.rank : ValueHelper → Nat
  | .fold | .groupTail => 16
  | .groupStep => 15
  | .tail => 17

def ValueHelper.specification (h : ValueHelper) : List String :=
  let value := [h.name] ++ expectedTokens "'Result"
  let ghost := match h with | .tail | .groupTail => expectedTokens "Ghost => Static," | _ => []
  h.signature ++ ["with"] ++ ghost ++ expectedTokens "Global => null," ++ inputs "Value.After" false false ++
    expectedTokens ", Post => (Runtime =>" ++ value ++ expectedTokens ".After = 0 or else" ++
    (if h == .fold then value ++ expectedTokens "= Value or else" else []) ++
    ["("] ++ value ++ expectedTokens ".After in Value.After" ++ (if h == .tail then [] else ["+", "1"]) ++
    expectedTokens ".. Text'Last + 1 and then" ++ value ++ expectedTokens ".Operands >= Value.Operands), Static => (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then" ++
    validOutput value ++ [")", ")"] ++ variant "Value.After" h.rank

structure Checked (tokens : List String) : Prop where
  position : ∀ h : PositionHelper, functionHeader h.name ";" tokens = some h.specification
  value : ∀ h : ValueHelper, functionHeader h.name ";" tokens = some h.specification
  binary : BinaryAfterSource.Checked tokens

end Silver.ScalarExpression.Native.OutputReader.Contracts
