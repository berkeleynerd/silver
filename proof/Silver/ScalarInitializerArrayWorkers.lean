module

public import Silver.ScalarInitializerArrayValueContracts

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayModels
open Compose SourceBridge NativeArrayValues

def Kind.modelCall (k : Kind) (state current parsed : String) :=
  [k.model] ++ expectedTokens "(Text, Source_State," ++ [state, ",", current, ",", "length", ",", parsed, ","] ++
  k.boundsActual ++ expectedTokens "Mask_First, Mask_After, Catalog)"

def Kind.fail (k : Kind) :=
  (match k with
   | .integer => []
   | .boolean => expectedTokens "Lemma_Parser_State_Equality (Invalid_State," ++ k.modelCall "result_state" "position" "parsed" ++ [")", ";"]) ++
  expectedTokens "return Invalid_State;"

def Kind.workerRead : Kind → List String
  | .integer => expectedTokens "Value : constant Scalar_Expressions.Expression_Result := Integer_Initializer (Text, Source_State, Current, Mask_First, Mask_After, Catalog);"
  | .boolean => expectedTokens "Value : constant Input_Result := Boolean_Initializer (Text, Source_State, Current, Mask_First, Mask_After, Catalog);"

def Kind.workerInvariants (k : Kind) :=
  let original := k.modelCall "result_state" "position" "parsed"
  let current := k.modelCall "result" "current" "parsed_count"
  expectedTokens "pragma Loop_Invariant (Parsed_Count in Parsed .. Length);" ++
  expectedTokens "pragma Loop_Invariant (Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used);" ++
  expectedTokens "pragma Loop_Invariant (Result.Array_Names.Used = Source_State.Array_Names.Used + Parsed_Count);" ++
  expectedTokens "pragma Loop_Invariant (Current in Position .. Text'Last + 1); pragma Loop_Invariant (Valid_State (Text, Result));" ++
  expectedTokens "pragma Loop_Invariant (Result = (Result_State with delta Direct_Callees => Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Result.Array_Names.Used, Values => Result.Array_Names.Values)));" ++
  expectedTokens "pragma Loop_Invariant (for all Slot in 1 .. Result_State.Array_Names.Used => Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot));" ++
  expectedTokens "pragma Loop_Invariant (for all Slot in Result_State.Array_Names.Used + 1 .. Result.Array_Names.Used =>" ++ expectedTokens (k.newCells "Result") ++ [")", ";"] ++
  expectedTokens "pragma Loop_Invariant (Static =>" ++ original ++ ["="] ++ current ++ [")", ";"] ++
  expectedTokens "pragma Loop_Invariant (Static => Same_Parser_State (" ++ original ++ [","] ++ current ++ expectedTokens "));" ++
  expectedTokens "pragma Loop_Variant (Increases => Parsed_Count);"

def Kind.workerStep (k : Kind) :=
  let ghost := expectedTokens "with Ghost => Static;"
  expectedTokens "declare Before : constant Parser_State := Result" ++ ghost ++ k.workerRead ++
  expectedTokens "Tail : constant Parser_State :=" ++ k.modelCall "before" "current" "parsed_count" ++ ghost ++
  expectedTokens "begin pragma Assert (Static => Same_Parser_State (Result, Before));" ++
  (match k with
   | .integer => []
   | .boolean => expectedTokens "Lemma_Boolean_Array_Values_Step (Text, Source_State, Before, Current, Length, Parsed_Count, Mask_First, Mask_After, Catalog, Value);") ++
  expectedTokens "if" ++ k.reject ++ ["then"] ++ k.fail ++
  expectedTokens "end if; declare Next_State : constant Parser_State := Put_Array_Value (Before," ++ k.cell ++ expectedTokens ", Value.Reads)" ++ ghost ++
  expectedTokens "Next_Position : constant Literal_Position := (if Parsed_Count + 1 < Length then Take_Token (Text," ++ k.cursor ++
  expectedTokens ", Comma) else" ++ k.cursor ++ [")"] ++ ghost ++
  expectedTokens "Next_Parsed : constant Array_Bindings.Element_Count := Parsed_Count + 1" ++ ghost ++
  expectedTokens "begin pragma Assert (Static => Tail =" ++ k.modelCall "next_state" "next_position" "next_parsed" ++ [")", ";"] ++
  expectedTokens "Parsed_Count := Parsed_Count + 1; Result := Put_Array_Value (Result," ++ k.cell ++ expectedTokens ", Value.Reads); Current :=" ++ k.cursor ++ [";"] ++
  expectedTokens "if Parsed_Count < Length then Current := Take_Token (Text, Current, Comma); if Current = 0 then" ++ k.fail ++ expectedTokens "end if; end if;" ++
  expectedTokens "pragma Assert (Static => Result = Next_State and then Current = Next_Position and then Parsed_Count = Next_Parsed);" ++
  expectedTokens "pragma Assert (Static => Same_Parser_State (Result, Next_State)); pragma Assert (Static => Tail =" ++
  k.modelCall "result" "current" "parsed_count" ++ expectedTokens ");" ++
  (match k with
   | .integer => []
   | .boolean => expectedTokens "Lemma_Parser_State_Same (" ++
     k.modelCall "result_state" "position" "parsed" ++ [","] ++
     k.modelCall "result" "current" "parsed_count" ++ expectedTokens ");") ++
  expectedTokens "end; end;"

def Kind.workerReturn (k : Kind) :=
  let final := expectedTokens "(Result with delta Position => Current)"
  expectedTokens "declare Completed : constant Parser_State :=" ++ k.modelCall "result" "current" "parsed_count" ++
  expectedTokens "with Ghost => Static; begin" ++
  (match k with
   | .integer =>
     expectedTokens "pragma Assert (Static => Completed =" ++ final ++ expectedTokens "); end; return" ++ final ++ [";"]
   | .boolean =>
     expectedTokens "return Final_State : constant Parser_State :=" ++ final ++
     expectedTokens "do pragma Assert (Static => Completed = Final_State); pragma Assert (Static => Valid_State (Text, Final_State));" ++
     expectedTokens "Lemma_Parser_State_Same (Completed, Final_State);" ++
     expectedTokens "Lemma_Parser_State_Equality (Final_State," ++ k.modelCall "result_state" "position" "parsed" ++ expectedTokens "); end return; end;") ++
  ["end", k.executable, ";"]

def Kind.worker (k : Kind) :=
  expectedTokens "Result : Parser_State := Result_State; Current : Literal_Position := Position; Parsed_Count : Array_Bindings.Element_Count := Parsed;" ++
  expectedTokens "begin if Current = 0 then" ++ k.fail ++ expectedTokens "end if; while Parsed_Count < Length loop" ++
  k.workerInvariants ++ k.workerStep ++ expectedTokens "end loop;" ++ k.workerReturn

structure Workers (tokens : List String) : Prop where
  integerHeader : functionHeader Kind.integer.executable "is" tokens = some Kind.integer.signature
  integerBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction Kind.integer.executable tokens = some Kind.integer.worker
  booleanHeader : functionHeader Kind.boolean.executable "is" tokens = some Kind.boolean.signature
  booleanBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction Kind.boolean.executable tokens = some Kind.boolean.worker

end Silver.ScalarFunctions.Initializers.NativeArrayModels
