module

public import Silver.ScalarInitializerMainChoices
public import Silver.ScalarOutputTextLoop
public import Silver.ComposeStringEquations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeTextObjects
open Occurrence Occurrence.Mixed Predicate Compose SourceBridge

def signature := expectedTokens "(Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State"

def aspects (name : String) := expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog)" ++
  expectedTokens "and then Valid_State (Text, State), Post => Valid_State (Text," ++ [name] ++ expectedTokens "'Result) and then (" ++
  [name] ++ expectedTokens "'Result.Position = 0 or else" ++ [name] ++ expectedTokens "'Result.Position > State.Position)"

def contextTokens := expectedTokens "Context : constant Body_Context := Initialization_Context (State, First, After);"

def actualContext := expectedTokens "Facts => Initial_Flow (Context), Declaration_Count => Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog);"

/-- The original body supplies every type-hiding guard, progress test and
binding field surrounding the current Character_At call. -/
def characterBodyTokens :=
  let old := StringNative.characterDeclarationBody.render
  old.takeWhile (· != "value") ++ contextTokens ++
    expectedTokens "Value : constant Value_Result := Character_At (Text, Take_Token (Text, Type_After, Assignment), State.Names, State.Scalar_Names," ++
    expectedTokens "State.Array_Names.Names, State.Array_Names.Values, True," ++ actualContext ++ old.dropWhile (· != "following")

/-- The original expression supplies the layout and bounds guards between
Following and Add_Binding. The current native result also copies Reads. -/
def stringBodyTokens :=
  let old := Expressions.stringDeclarationBody.render
  old.takeWhile (· != "value") ++ contextTokens ++
    expectedTokens "Value : constant Expression_Result := Expression_At (Text, Take_Token (Text, Type_After, Assignment), State.Names, State.Scalar_Names," ++
    expectedTokens "(First /= 0 and then After > First and then Take_Token (Text, First, Integer_Name) = After) or else Boolean_Hides_Integer (Text, State.Boolean_Names)" ++
    expectedTokens "or else State.Hiding.Integer_Hidden, State.Array_Names.Names, State.Array_Names.Values, True, State.Context_First," ++
    actualContext ++ (old.dropWhile (· != "following")).takeWhile (· != "add_binding") ++
    expectedTokens "Add_Binding (State, First, After, (After => Value.After, Value_First => 0, Minimum_Length => Value.Minimum_Length, Static_Length => Value.Static_Length," ++
    expectedTokens "Dynamic_Seen => Value.Dynamic_Count = 1, Nonliteral_Seen => Value.Named_Seen, Empty_Value => Value.Empty_Value, Reference => 0, Operands => 1," ++
    expectedTokens "First_Index => Value.First_Index, Last_Index => Value.Last_Index, Reads => Value.Reads), Constant_After = 0, Following))"

structure Checked (tokens : List String) : Prop where
  characterSpec : functionHeader "character_declaration_at" ";" tokens = some (signature ++ aspects "character_declaration_at")
  characterHeader : functionHeader "character_declaration_at" "is" tokens = some signature
  characterBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "character_declaration_at" tokens = some characterBodyTokens
  stringSpec : functionHeader "string_declaration_at" ";" tokens = some (signature ++ aspects "string_declaration_at")
  stringHeader : functionHeader "string_declaration_at" "is" tokens = some signature
  stringBody : expressionDeclaration "string_declaration_at" tokens = some (stringBodyTokens, [])

/-- Operands keep their complete native result. The declaration uses its
pre-widening scalar names, physical interval cells and incoming catalogue. -/
structure Readers where
  character : Source → Nat → BindingEnvironment → ScalarExpression.Environment → ArrayBindings.Table →
    ArrayBindings.InitializerCells.Storage → Bool → ActiveFlow → Nat → ParseContext → Visibility.Catalog → NativeText.Atom
  string : Source → Nat → BindingEnvironment → ScalarExpression.Environment → Bool → ArrayBindings.Table →
    ArrayBindings.InitializerCells.Storage → Bool → Nat → ActiveFlow → Nat → ParseContext → Visibility.Catalog → NativeText.Result

def characterResult (read : Readers) (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (catalog : Visibility.Catalog) :=
  let c := textObjectContext text s
  read.character text (TextKind.character.valueFirst text s) s.names s.scalarNames s.arrayNames.table cells true
    (booleanDeclarationFacts s) c.declarationCount c catalog

def stringResult (read : Readers) (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (catalog : Visibility.Catalog) :=
  let c := textObjectContext text s
  read.string text (TextKind.string.valueFirst text s) s.names s.scalarNames (declarationIntegerHidden text s)
    s.arrayNames.table cells true s.contextFirst (booleanDeclarationFacts s) c.declarationCount c catalog

def store (text : Source) (s : ParserState) (value : ValueResult) (following : Nat) (character : Bool) :=
  addBinding s (declarationFirst text s) (declarationAfter text s) value (decide (declarationConstantAfter text s = 0)) following character

def characterAllowed (text : Source) (s : ParserState) (arguments : Bool) (value : ValueResult) : Prop :=
  let following := fixedAfter text value.after ";" false
  characterDeclarationRejected text s arguments {characterDeclarationParts text s with value, following} = false ∧
    s.position < following

instance {text s arguments value} : Decidable (characterAllowed text s arguments value) := by
  unfold characterAllowed
  infer_instance

def finishCharacter (text : Source) (s : ParserState) (arguments : Bool) (value : ValueResult) :=
  if characterAllowed text s arguments value then store text s value (fixedAfter text value.after ";" false) true
  else invalidState

def stringAllowed (text : Source) (s : ParserState) (arguments : Bool) (value : ExpressionResult) : Prop :=
  newNameAllowed text s (declarationFirst text s) (declarationAfter text s) arguments = true ∧
    fixedAfter text value.after ";" false ≠ 0 ∧ s.names.length ≠ maxBindings ∧ declarationStringTypeHidden text s = false ∧
    fits value maxSourceLength = true ∧ value.emptyValue = false ∧ value.minimumLength = value.staticLength ∧
    fixedDeclarationBounds value (s.names.length + 1) = true

instance {text s arguments value} : Decidable (stringAllowed text s arguments value) := by
  unfold stringAllowed
  infer_instance

def finishString (text : Source) (s : ParserState) (arguments : Bool) (value : ExpressionResult) :=
  if stringAllowed text s arguments value then store text s value.value (fixedAfter text value.after ";" false) false
  else invalidState

def asAtom (v : NativeText.Result) : NativeText.Atom := ⟨v.toExpressionResult.value, v.reads⟩

def character (r : Readers) (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) :=
  finishCharacter text s arguments (characterResult r text s cells catalog).toValueResult

def string (r : Readers) (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) :=
  finishString text s arguments (stringResult r text s cells catalog).toExpressionResult

/-- Preserve the full Value_Result used as Add_Binding's argument, including
the read mask even though bindings do not store a read-effect field. -/
theorem string_install {r text s cells arguments catalog}
    (ok : stringAllowed text s arguments (stringResult r text s cells catalog).toExpressionResult) :
    string r text s cells arguments catalog =
      store text s (asAtom (stringResult r text s cells catalog)).toValueResult
        (fixedAfter text (stringResult r text s cells catalog).after ";" false) false := ite_eq_left ok

abbrev Decoded := Mixed.Parsed TextReading × TextEstimate

def operand (file : OriginalFile) (s : ParserState) (before : Facts) (ctx : EntryContext) (scope : Scope)
    (kind : TextKind) (g : StoredReaders file) : Option Decoded := do
  let grammar := textGrammar (textObjectContext file.prefixBytes s) (textObjectIntegers s g.integers) kind
  let value ← grammar.read (kind.valueFirst file.prefixBytes s)
  let estimate ← value.value.term.estimate file.prefixBytes s before ctx scope
  return (value, estimate)

def row (text : Source) (v : Decoded) : TextObjectRead := ⟨v.1, v.2, fixedAfter text v.1.after ";" false⟩

private theorem sourceRow (file : OriginalFile) (s : ParserState) (before : Facts) (ctx : EntryContext) (scope : Scope)
    (arguments : Bool) (kind : TextKind) (g : StoredReaders file) :
    readTextObject file arguments s before ctx scope kind g.integers =
      (operand file s before ctx scope kind g).bind (fun a =>
        if (row file.prefixBytes a).Accepted file.prefixBytes s arguments kind then some (row file.prefixBytes a) else none) := by
  simp only [operand, readTextObject, Option.bind_eq_bind, Option.bind_assoc, Option.bind_some, pure, row]
  rfl

def characterValueOf : Option Decoded → ValueResult
  | none => invalidValue
  | some a => characterValue a.1.after a.1.value.term.term.nonliteral

def stringValueOf : Option Decoded → ExpressionResult
  | none => invalidExpression
  | some a => a.2.stringResult a.1.after a.1.value.term.term.nonliteral

theorem character_projected (file : OriginalFile) (s : ParserState) (before : Facts) (ctx : EntryContext)
    (scope : Scope) (arguments : Bool) (g : StoredReaders file) :
    finishCharacter file.prefixBytes s arguments (characterValueOf (operand file s before ctx scope .character g)) =
      MainDispatch.project (fun r : TextObjectRead => r.nextState file.prefixBytes s .character)
        (readTextObject file arguments s before ctx scope .character g.integers) := by
  rw [sourceRow file s before ctx scope arguments .character g]
  cases input : operand file s before ctx scope .character g with
  | none =>
    have no : ¬characterAllowed file.prefixBytes s arguments invalidValue := fun h => Nat.not_lt_zero _ h.2
    exact ite_eq_right no
  | some a =>
    change (if characterAllowed file.prefixBytes s arguments (characterValueOf (some a)) then _ else _) =
      MainDispatch.project _ (if (row file.prefixBytes a).Accepted file.prefixBytes s arguments .character then _ else _)
    by_cases ok : (row file.prefixBytes a).Accepted file.prefixBytes s arguments .character
    · rw [ite_eq_left ok, ite_eq_left (show characterAllowed file.prefixBytes s arguments (characterValueOf (some a)) from ok)]; rfl
    · rw [ite_eq_right ok, ite_eq_right (show ¬characterAllowed file.prefixBytes s arguments (characterValueOf (some a)) from ok)]; rfl

theorem string_projected (file : OriginalFile) (s : ParserState) (before : Facts) (ctx : EntryContext)
    (scope : Scope) (arguments : Bool) (g : StoredReaders file) :
    finishString file.prefixBytes s arguments (stringValueOf (operand file s before ctx scope .string g)) =
      MainDispatch.project (fun r : TextObjectRead => r.nextState file.prefixBytes s .string)
        (readTextObject file arguments s before ctx scope .string g.integers) := by
  rw [sourceRow file s before ctx scope arguments .string g]
  cases input : operand file s before ctx scope .string g with
  | none =>
    have no : ¬stringAllowed file.prefixBytes s arguments invalidExpression := fun h => h.2.1 rfl
    exact ite_eq_right no
  | some a =>
    change (if stringAllowed file.prefixBytes s arguments (stringValueOf (some a)) then _ else _) =
      MainDispatch.project _ (if (row file.prefixBytes a).Accepted file.prefixBytes s arguments .string then _ else _)
    by_cases ok : (row file.prefixBytes a).Accepted file.prefixBytes s arguments .string
    · rw [ite_eq_left ok, ite_eq_left (show stringAllowed file.prefixBytes s arguments (stringValueOf (some a)) from ok)]; rfl
    · rw [ite_eq_right ok, ite_eq_right (show ¬stringAllowed file.prefixBytes s arguments (stringValueOf (some a)) from ok)]; rfl

end Silver.ScalarFunctions.Initializers.NativeTextObjects
