module

public import Silver.ScalarOutputImageAtom
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.Compose.ResultRecords
open SourceBridge ScalarReadEffects
open ScalarFunctions.Occurrence.Mixed.NativeText

/-- The same named association supplies its native tokens and writes its typed
component. Complete invalid aggregates overwrite even nonempty incoming reads. -/
inductive Association (ρ : Type) where
  | zero (name : String) (set : ρ → Nat → ρ)
  | flag (name : String) (value : Bool) (set : ρ → Bool → ρ)
  | singleton (name : String) (value : Nat) (set : ρ → Integer.Interval → ρ)
  | reads (set : ρ → ReadEffect → ρ)

def Association.render : Association ρ → List String
  | .zero name _ => [name, "=>", "0"]
  | .flag name value _ => [name, "=>", if value then "true" else "false"]
  | .singleton name value _ => [name, "=>", "scalars", ".", "singleton", "(", toString value, ")"]
  | .reads _ => expectedTokens "Reads => Scalar_Expressions.No_Reads"

def Association.apply (record : ρ) : Association ρ → ρ
  | .zero _ set => set record 0
  | .flag _ value set => set record value
  | .singleton _ value set => set record (.singleton value)
  | .reads set => set record noReads

def invalidTokens (typeName : String) (fields : List (Association ρ)) : List String :=
  ["constant", typeName, ":=", "("] ++ (List.intersperse [","] (fields.map Association.render)).flatten ++ [")"]

def recordEnd := expectedTokens "First_Index, Last_Index : Scalars.Interval; Reads : Scalar_Expressions.Read_Effect; end record"

def valueRecord := expectedTokens "record After, Value_First : Literal_Position; Minimum_Length, Static_Length : Capacity_Value;" ++
  expectedTokens "Dynamic_Seen, Nonliteral_Seen, Empty_Value : Boolean; Reference : Binding_Count; Operands : Natural range 0 .. Max_Expression_Operands;" ++ recordEnd

def resultRecord := expectedTokens "record After : Literal_Position; Minimum_Length, Static_Length : Capacity_Value;" ++
  expectedTokens "Dynamic_Count : Operand_Count; Named_Seen, Empty_Value : Boolean;" ++ recordEnd

def stateRecord := expectedTokens "record Position : Literal_Position; Minimum_Length, Static_Length : Capacity_Value;" ++
  expectedTokens "Dynamic_Count, Operands : Operand_Count; Depth : Literal_Position; Named_Seen, Need_Operand, Complete, Empty_Value : Boolean;" ++ recordEnd

def valueFields : List (Association Atom) := [
  .zero "after" (fun r v => {r with after := v}),
  .zero "value_first" (fun r v => {r with valueFirst := v}),
  .zero "minimum_length" (fun r v => {r with minimumLength := v}),
  .zero "static_length" (fun r v => {r with staticLength := v}),
  .flag "dynamic_seen" false (fun r v => {r with dynamicSeen := v}),
  .flag "nonliteral_seen" false (fun r v => {r with nonliteralSeen := v}),
  .flag "empty_value" false (fun r v => {r with emptyValue := v}),
  .zero "reference" (fun r v => {r with reference := v}),
  .zero "operands" (fun r v => {r with operands := v}),
  .reads (fun r v => {r with reads := v}),
  .singleton "first_index" 1 (fun r v => {r with firstIndex := v}),
  .singleton "last_index" 0 (fun r v => {r with lastIndex := v})]

def resultFields : List (Association Result) := [
  .zero "after" (fun r v => {r with after := v}),
  .zero "minimum_length" (fun r v => {r with minimumLength := v}),
  .zero "static_length" (fun r v => {r with staticLength := v}),
  .zero "dynamic_count" (fun r v => {r with dynamicCount := v}),
  .flag "named_seen" false (fun r v => {r with namedSeen := v}),
  .flag "empty_value" false (fun r v => {r with emptyValue := v}),
  .reads (fun r v => {r with reads := v}),
  .singleton "first_index" 1 (fun r v => {r with firstIndex := v}),
  .singleton "last_index" 0 (fun r v => {r with lastIndex := v})]

def stateFields : List (Association Scan) := [
  .zero "position" (fun r v => {r with position := v}),
  .zero "minimum_length" (fun r v => {r with minimumLength := v}),
  .zero "static_length" (fun r v => {r with staticLength := v}),
  .zero "dynamic_count" (fun r v => {r with dynamicCount := v}),
  .zero "operands" (fun r v => {r with operands := v}),
  .zero "depth" (fun r v => {r with depth := v}),
  .flag "named_seen" false (fun r v => {r with namedSeen := v}),
  .flag "need_operand" true (fun r v => {r with needOperand := v}),
  .flag "complete" false (fun r v => {r with complete := v}),
  .flag "empty_value" false (fun r v => {r with emptyValue := v}),
  .reads (fun r v => {r with reads := v}),
  .singleton "first_index" 1 (fun r v => {r with firstIndex := v}),
  .singleton "last_index" 0 (fun r v => {r with lastIndex := v})]

theorem invalid_value (prior : Atom) :
    valueFields.foldl (fun r assoc => assoc.apply r) prior = ImageAtom.invalidAtom := rfl

theorem invalid_expression (prior : Result) :
    resultFields.foldl (fun r assoc => assoc.apply r) prior = ScalarFunctions.Occurrence.Mixed.NativeText.invalid := rfl

theorem invalid_state (prior : Scan) :
    stateFields.foldl (fun r assoc => assoc.apply r) prior = ⟨invalidExpressionState, noReads⟩ := rfl

/-- Original payload projections plus Reads determine every field even when
the effect records arbitrary state bits or a watched-object occurrence. -/
theorem fields (atom : Atom) (result : Result) (state : Scan) :
    (⟨atom.toValueResult, atom.reads⟩ : Atom) = atom ∧
    (⟨result.toExpressionResult, result.reads⟩ : Result) = result ∧
    (⟨state.toExpressionState, state.reads⟩ : Scan) = state := ⟨rfl, rfl, rfl⟩

structure Checked (tokens : List String) : Prop where
  atom : Lexical.SourceBridge.recordDeclaration "value_result" tokens = some valueRecord
  result : Lexical.SourceBridge.recordDeclaration "expression_result" tokens = some resultRecord
  state : Lexical.SourceBridge.recordDeclaration "expression_state" tokens = some stateRecord
  invalidAtom : Source.declaration "invalid_value" tokens = some (invalidTokens "value_result" valueFields)
  invalidResult : Source.declaration "invalid_expression" tokens = some (invalidTokens "expression_result" resultFields)
  invalidState : Source.declaration "invalid_expression_state" tokens = some (invalidTokens "expression_state" stateFields)

end Silver.Compose.ResultRecords
