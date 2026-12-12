module

public import Silver.ScalarOutputManyInputs
public import Silver.ScalarOutputUserCall
public import Silver.PredicateAssociationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
open PackageBindings ScalarAssociations ScalarReadEffects SourceBridge

def Update.Value : Update → Type
  | .cursor => Nat | .named => Bool | .seen => FormalSet | .reads => ReadEffect

inductive Argument (field : Update) | incoming | updated

def Argument.value (old : Iteration) (step : Step) (combined : ReadEffect) :
    {field : Update} → Argument field → field.Value
  | .cursor, .incoming => old.cursor | .cursor, .updated => step.after
  | .named, .incoming => old.named | .named, .updated => step.named
  | .seen, .incoming => old.seen | .seen, .updated => markFormal old.seen step.selected
  | .reads, .incoming => old.reads | .reads, .updated => combined

def Argument.render : {field : Update} → Argument field → List String
  | .cursor, .incoming => ["position"] | .cursor, .updated => expectedTokens "Step.After"
  | .named, .incoming => ["named"] | .named, .updated => expectedTokens "Step.Named"
  | .seen, .incoming => ["seen"] | .seen, .updated => expectedTokens "Mark_Input (Seen, Step.Selected)"
  | .reads, .incoming => ["reads"] | .reads, .updated => ["combined"]

/-- The recursive call carries each active formal with its declared type.
The read-effect argument carries both private-state and watched-object reads. -/
structure TailArguments where
  cursor : Argument .cursor
  named : Argument .named
  seen : Argument .seen
  reads : Argument .reads

def tailArguments : TailArguments := ⟨.updated, .updated, .updated, .updated⟩

def TailArguments.next (a : TailArguments) (old : Iteration) (step : Step) (combined : ReadEffect) : Iteration :=
  ⟨a.cursor.value old step combined, a.named.value old step combined,
    a.seen.value old step combined, a.reads.value old step combined⟩

def TailArguments.render (a : TailArguments) : List String :=
  expectedTokens "declare Step : constant Input_Step := Read_Input_Step (Text, Context, Position, Facts, Catalog, Head, Policy, Initials, First, Last, Ordinal, Named, Seen);" ++
  expectedTokens "begin (if Step.After = 0 then Invalid_Input else (declare Combined : constant Scalar_Expressions.Read_Effect := Scalar_Expressions.Union_Reads (Reads, Step.Reads); begin (if Ordinal = Last then (Step.After, Combined) else Input_Tail_Model (Text, Context," ++
  a.cursor.render ++ expectedTokens ", Facts, Catalog, Head, Policy, Initials, First, Last, Ordinal + 1," ++
  a.named.render ++ [","] ++ a.seen.render ++ [","] ++ a.reads.render ++ [")", ")", ")", ")"]

def modelTail (a : TailArguments) (read : Nat → Iteration → Step) (last : Nat) :
    Nat → Nat → Iteration → NativeInput.Result
  | 0, _, _ => NativeInput.invalid
  | fuel + 1, ordinal, state =>
    let step := read ordinal state
    if step.after = 0 then NativeInput.invalid else
      let combined := unionReads state.reads step.reads
      if ordinal = last then ⟨step.after, combined⟩ else
        modelTail a read last fuel (ordinal + 1) (a.next state step combined)

theorem modelTail_loop (read : Nat → Iteration → Step) (last first count : Nat) (state : Iteration) :
    modelTail tailArguments read last count first state = run updates read last (List.range' first count) state := by
  induction count generalizing first state with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, modelTail, run]
    split
    · rfl
    · split
      · rfl
      · exact ih _ _

def inputCommon := expectedTokens "Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)"
def windowPre := expectedTokens "and then Valid_Function_Head (Catalog, Head) and then First <= Ordinal and then Ordinal <= Last and then Last <= Input_Limit (Catalog, Head)"
def variant (rank : String) := expectedTokens ", Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases =>" ++ [rank, ")"]

def cursorPost (name invalid : String) : List String :=
  let r := [name, "'", "result"]
  expectedTokens ", Post => (Runtime => (if" ++ r ++ expectedTokens ".After = 0 then" ++ r ++ ["=", invalid, "else"] ++
    r ++ expectedTokens ".After in Position + 1 .. Text'Last + 1"

def readsPost (name : String) : List String :=
  let r := [name, "'", "result"]
  expectedTokens "Valid_Result_Reads (Catalog, Policy.Watch," ++ r ++ expectedTokens ".After," ++ r ++ expectedTokens ".Reads)"

def modelHeader := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy; Initials : Array_Bindings.Element_Array; First, Last, Ordinal : Functions.Formal_Index; Named : Boolean; Seen : Function_Input_Set; Reads : Scalar_Expressions.Read_Effect) return Input_Result"

/-- The original forward contracts distinguish interval and read-effect
obligations at each call. The Ghost declaration supplies the functional
side of the executable loop's equality. -/
structure ContractsChecked (tokens : List String) : Prop where
  policy : Lexical.SourceBridge.recordDeclaration "input_policy" tokens = some (expectedTokens
    "record Mask : Packages.Name_Span; Array_Reads : Scalar_Expressions.Array_Read_Mode; Watch : Watched_Object; end record")
  ordinary : Source.declaration "ordinary_input" tokens = some (expectedTokens
    "constant Input_Policy := (Packages.No_Name, Scalar_Expressions.All_Elements, No_Watched_Object)")
  result : Lexical.SourceBridge.recordDeclaration "input_result" tokens = some (expectedTokens
    "record After : Literal_Position; Reads : Scalar_Expressions.Read_Effect; end record")
  invalidResult : Source.declaration "invalid_input" tokens = some (expectedTokens
    "constant Input_Result := (0, Scalar_Expressions.No_Reads)")
  inputSet : typeDeclaration "function_input_set" tokens = some (expectedTokens "array (Functions.Formal_Index) of Boolean with Pack")
  noInputs : Source.declaration "no_function_inputs" tokens = some (expectedTokens "constant Function_Input_Set := (others => False)")
  stepRecord : Lexical.SourceBridge.recordDeclaration "input_step" tokens = some (expectedTokens
    "record After : Literal_Position; Selected : Functions.Formal_Count; Named : Boolean; Reads : Scalar_Expressions.Read_Effect; end record")
  invalidStep : Source.declaration "invalid_input_step" tokens = some (expectedTokens "constant Input_Step := (0, 0, False, Scalar_Expressions.No_Reads)")
  mark : functionHeader "mark_input" ";" tokens = some (expectedTokens
    "(Seen : Function_Input_Set; Slot : Functions.Formal_Index) return Function_Input_Set with Global => null, Post => (for all I in Functions.Formal_Index => Mark_Input'Result (I) = (if I = Slot then True else Seen (I)))")
  input : functionHeader "read_function_input" ";" tokens = some (NativeInput.header ++ expectedTokens "with Global => null, Pre =>" ++ inputCommon ++
    cursorPost "read_function_input" "invalid_input" ++ expectedTokens "), Static =>" ++ readsPost "read_function_input" ++ [")"] ++ variant "74")
  step : functionHeader "read_input_step" ";" tokens = some (stepHeader ++ expectedTokens "with Global => null, Pre =>" ++ inputCommon ++ windowPre ++
    cursorPost "read_input_step" "invalid_input_step" ++ expectedTokens "and then Read_Input_Step'Result.Selected in First .. Last and then not Seen (Read_Input_Step'Result.Selected)), Static =>" ++
    readsPost "read_input_step" ++ [")"] ++ variant "75")
  model : functionHeader "input_tail_model" ";" tokens = some (modelHeader ++ expectedTokens "with Ghost => Static, Global => null, Pre =>" ++ inputCommon ++ windowPre ++
    cursorPost "input_tail_model" "invalid_input" ++ expectedTokens "), Static => (if Valid_Read_Effect (Catalog, Policy.Watch, Reads) then" ++
    readsPost "input_tail_model" ++ [")", ")"] ++ variant "76")
  modelImpl : functionHeader "input_tail_model" "is" tokens = some modelHeader
  modelBody : expressionDeclaration "input_tail_model" tokens = some (tailArguments.render, [])
  loop : functionHeader "read_many_inputs" ";" tokens = some (loopHeader ++ expectedTokens "with Global => null, Pre =>" ++ inputCommon ++
    expectedTokens "and then Valid_Function_Head (Catalog, Head) and then First < Last and then Last <= Input_Limit (Catalog, Head)" ++
    cursorPost "read_many_inputs" "invalid_input" ++ expectedTokens "), Static => Read_Many_Inputs'Result = Input_Tail_Model (Text, Context, Position, Facts, Catalog, Head, Policy, Initials, First, Last, First, False, No_Function_Inputs, Scalar_Expressions.No_Reads) and then" ++
    readsPost "read_many_inputs" ++ [")"] ++ variant "77")
  call : functionHeader "read_user_call" ";" tokens = some (UserCall.header ++ expectedTokens "with Global => null, Pre =>" ++ inputCommon ++
    expectedTokens ", Post => (Runtime => (if Read_User_Call'Result.After = 0 then Read_User_Call'Result = Scalar_Expressions.Invalid else Read_User_Call'Result.After in Position + 1 .. Text'Last + 1 and then Read_User_Call'Result.Operands = 1 and then not Read_User_Call'Result.Static), Static =>" ++
    readsPost "read_user_call" ++ expectedTokens "and then (if Read_User_Call'Result.After /= 0 then (declare Head : constant Function_Head := Call_Function_Head (Text, Context, Catalog, Position, Policy.Mask, Protected_Getter); begin Valid_Function_Head (Catalog, Head) and then Function_Signature (Catalog, Head).Result_Kind = Expected_Kind and then Read_User_Call'Result.Bounds = Function_Signature (Catalog, Head).Result_Bounds)))" ++ variant "11")

end Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
