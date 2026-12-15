module

public import Silver.ScalarInitializerMainTypes
public import Silver.ScalarCallLocalFunction
public import Silver.ScalarCallFunctionBodyNative
public import Silver.ScalarCallProcedureBodyNative
public import Silver.ScalarCallSummaryExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainDispatch
open Occurrence Predicate Compose SourceBridge

/-- Each state variable names the helper that initialized it in Declaration_At.
The four object helpers also receive Main_Catalog at this declaration cursor. -/
inductive Arm | function | procedure | arrayType | subtype | integer | array | boolean | character
  deriving DecidableEq

def Arm.helper : Arm → String
  | .function => "function_declaration_at"
  | .procedure => "procedure_declaration_at"
  | .arrayType => "array_type_declaration_at"
  | .subtype => "subtype_declaration_at"
  | .integer => "scalar_declaration_at"
  | .array => "array_declaration_at"
  | .boolean => "boolean_declaration_at"
  | .character => "character_declaration_at"

def Arm.localName : Arm → String
  | .function => "function_state"
  | .procedure => "procedure_state"
  | .arrayType => "array_type_state"
  | .subtype => "subtype_state"
  | .integer => "scalar_state"
  | .array => "array_state"
  | .boolean => "boolean_state"
  | .character => "character_state"

def Arm.takesCatalog : Arm → Bool
  | .function | .procedure | .arrayType | .subtype => false
  | .integer | .array | .boolean | .character => true

def arms : List Arm := [.function, .procedure, .arrayType, .subtype, .integer, .array, .boolean, .character]

def Arm.binding (a : Arm) : List String :=
  [a.localName] ++ expectedTokens ": constant Parser_State :=" ++ [a.helper] ++
    expectedTokens "(Text, State, Arguments" ++ (if a.takesCatalog then expectedTokens ", Catalog" else []) ++ expectedTokens ");"

def Arm.guard (a : Arm) : List String :=
  [a.localName] ++ expectedTokens ".Position /= 0 then" ++ [a.localName]

def choices : List Arm → List String
  | [] => expectedTokens "else String_Declaration_At (Text, State, Arguments, Catalog)"
  | a :: rest => ["elsif"] ++ a.guard ++ choices rest

def declarationTokens : List String :=
  expectedTokens "declare Catalog : constant Function_Catalog := Main_Catalog (State, Library_Info);" ++
  arms.flatMap Arm.binding ++ expectedTokens "begin (" ++
  (match arms with | [] => [] | a :: rest => ["if"] ++ a.guard ++ choices rest) ++ [")"]

structure Calls where
  function : Mixed.FunctionBodyNative.Calls
  procedure : Mixed.ProcedureBodyNative.Calls
  integer : Source → ParserState → Bool → Visibility.Catalog → ParserState
  array : Source → ParserState → Bool → Visibility.Catalog → ParserState
  boolean : Source → ParserState → Bool → Visibility.Catalog → ParserState
  character : Source → ParserState → Bool → Visibility.Catalog → ParserState
  string : Source → ParserState → Bool → Visibility.Catalog → ParserState

def Arm.read (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool) (catalog : Visibility.Catalog) : Arm → ParserState
  | .function => Mixed.FunctionBodyNative.declaration calls.function text state arguments
  | .procedure => Mixed.ProcedureBodyNative.declaration calls.procedure text state arguments
  | .arrayType => arrayTypeDeclarationAt text state arguments
  | .subtype => subtypeDeclarationAt text state arguments
  | .integer => calls.integer text state arguments catalog
  | .array => calls.array text state arguments catalog
  | .boolean => calls.boolean text state arguments catalog
  | .character => calls.character text state arguments catalog

def select (read : Arm → ParserState) : List Arm → Option Arm
  | [] => none
  | a :: rest => if (read a).position ≠ 0 then some a else select read rest

def declaration (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool)
    (info : PackageBindings.Metadata) : ParserState :=
  let catalog := mainCatalog state info
  let read := Arm.read calls text state arguments catalog
  match select read arms with
  | some a => read a
  | none => calls.string text state arguments catalog

def signature : List String :=
  expectedTokens "(Text : String; State : Parser_State; Arguments : Boolean; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Parser_State"

def validInputs : List String :=
  expectedTokens "Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text, State) and then Library_Info.Completed <= Library_Info.Routine_Count"

def declarationsTokens : List String :=
  expectedTokens "if State.Position = 0 then Invalid_State elsif Take_Token (Text, State.Position, Begin_Keyword) /= 0 then State" ++
  expectedTokens "elsif Declaration_At (Text, State, Arguments, Library_Info).Position = 0 then Invalid_State" ++
  expectedTokens "else Declarations_At (Text, Declaration_At (Text, State, Arguments, Library_Info), Arguments, Library_Info)"

def readTokens : List String :=
  expectedTokens "Result : Parser_State := State; begin while Result.Position /= 0 loop pragma Loop_Invariant (Valid_State (Text, Result));" ++
  expectedTokens "pragma Loop_Invariant (Static => Declarations_At (Text, State, Arguments, Library_Info) = Declarations_At (Text, Result, Arguments, Library_Info));" ++
  expectedTokens "pragma Loop_Variant (Increases => Result.Position); if Take_Token (Text, Result.Position, Begin_Keyword) /= 0 then return Result; end if;" ++
  expectedTokens "Result := Declaration_At (Text, Result, Arguments, Library_Info); end loop; return Invalid_State; end Read_Declarations;"

def catalogTokens : List String :=
  expectedTokens "(Formal_Count => 0, Role => Main_Unit, Allows_Protected_Calls => True, Locals => Frame.Functions, Library_Info => Library_Info," ++
  expectedTokens "Type_Names => Frame.Subtype_Names, Formals => (others => Packages.No_Name))"

def declarationContract := signature ++ expectedTokens "with Global => null, Pre =>" ++ validInputs ++
    expectedTokens ", Post => Valid_State (Text, Declaration_At'Result) and then (Declaration_At'Result.Position = 0 or else Declaration_At'Result.Position > State.Position)"

def declarationsContract := signature ++ expectedTokens "with Ghost => Static, Global => null, Pre =>" ++ validInputs ++
    expectedTokens ", Post => Valid_State (Text, Declarations_At'Result), Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position)"

def readContract := signature ++ expectedTokens "with Global => null, Pre =>" ++ validInputs ++
    expectedTokens ", Post => (Static => Valid_State (Text, Read_Declarations'Result) and then (Read_Declarations'Result = Declarations_At (Text, State, Arguments, Library_Info)))"

structure Checked (tokens : List String) : Prop where
  catalogHeader : functionHeader "main_catalog" "is" tokens = some (expectedTokens
    "(Frame : Parser_State; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Function_Catalog")
  catalogBody : expressionDeclaration "main_catalog" tokens = some (catalogTokens, expectedTokens "with Global => null")
  declarationSpec : functionHeader "declaration_at" ";" tokens = some declarationContract
  declarationHeader : functionHeader "declaration_at" "is" tokens = some signature
  declarationBody : Source.expressionBody "declaration_at" tokens = some declarationTokens
  declarationsSpec : functionHeader "declarations_at" ";" tokens = some declarationsContract
  declarationsHeader : functionHeader "declarations_at" "is" tokens = some signature
  declarationsBody : Source.expressionBody "declarations_at" tokens = some declarationsTokens
  readHeader : functionHeader "read_declarations" "is" tokens = some signature
  readSpec : functionHeader "read_declarations" ";" tokens = some readContract
  readBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_declarations" tokens = some readTokens

/-- The recursive ghost scanner and the imperative reader both stop at the
first written begin. Each other successful iteration uses the original
Declaration_At call with the same arguments and library metadata. -/
inductive Iterations (text : Source) (step : ParserState → ParserState) : ParserState → ParserState → Prop
  | done {state} : state.position ≠ 0 → fixedAfter text state.position "begin" true ≠ 0 → Iterations text step state state
  | next {state final} : state.position ≠ 0 → fixedAfter text state.position "begin" true = 0 →
      (step state).position ≠ 0 → Iterations text step (step state) final → Iterations text step state final

def scan (text : Source) (step : ParserState → ParserState) : Nat → ParserState → ParserState
  | 0, _ => invalidState
  | n + 1, state =>
    if state.position = 0 then invalidState
    else if fixedAfter text state.position "begin" true ≠ 0 then state
    else if (step state).position = 0 then invalidState
    else scan text step n (step state)

theorem Iterations.fuel {text step state final} (source : Iterations text step state final)
    (advance : ∀ frame, frame.position ≠ 0 → (step frame).position ≠ 0 →
      remainingAt text (step frame).position < remainingAt text frame.position) :
    ∀ fuel, remainingAt text state.position < fuel → scan text step fuel state = final := by
  induction source with
  | done positive stop =>
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ n => rw [scan, ite_eq_right positive, ite_eq_left stop]
  | @next state final positive more chosen _ ih =>
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ n =>
      have decrease := advance state positive chosen
      rw [scan, ite_eq_right positive, ite_eq_right (not_not_intro more), ite_eq_right chosen, ih n (by omega)]

theorem scan_source {text step fuel state} (success : (scan text step fuel state).position ≠ 0) :
    Iterations text step state (scan text step fuel state) := by
  induction fuel generalizing state with
  | zero => exact False.elim (success rfl)
  | succ n ih =>
    rw [scan] at success ⊢
    split at success
    · exact False.elim (success rfl)
    · rename_i positive
      rw [ite_eq_right positive]
      split at success
      · rename_i stop
        rw [ite_eq_left stop]
        exact .done positive stop
      · rename_i more
        rw [ite_eq_right more]
        split at success
        · exact False.elim (success rfl)
        · rename_i chosen
          rw [ite_eq_right chosen]
          exact .next positive (by omega) chosen (ih success)

end Silver.ScalarFunctions.Initializers.MainDispatch
