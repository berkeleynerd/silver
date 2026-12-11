module

public import Silver.ScalarInitializerNativeArrayModels
public import Silver.ScalarInitializerNativeInteger
public import Silver.ScalarInitializerNativeBoolean

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayReads
open Occurrence Predicate Compose SourceBridge NativeArrayModels

def booleanSignature := expectedTokens "(Text : String; State : Parser_State; Position, Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog) return Input_Result"

def booleanContext := expectedTokens "Context : constant Body_Context := Initialization_Context (State, Mask_First, Mask_After);"

def booleanPre := expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog)" ++
  expectedTokens "and then Valid_State (Text, State) and then Position <= Text'Last + 1 and then Valid_Name_State (Text, Mask_First, Mask_After),"

def booleanBound (name : String) := [name] ++ expectedTokens "'Result.After = 0 or else" ++ [name] ++ expectedTokens "'Result.After in Position + 1 .. Text'Last + 1"

structure Checked (tokens : List String) : Prop where
  modelSpec : functionHeader "boolean_initializer_model" ";" tokens =
    some (booleanSignature ++ expectedTokens "with Ghost => Static, Global => null," ++ booleanPre ++ expectedTokens "Post =>" ++ booleanBound "boolean_initializer_model")
  modelHeader : functionHeader "boolean_initializer_model" "is" tokens = some booleanSignature
  modelBody : expressionDeclaration "boolean_initializer_model" tokens =
    some (["declare"] ++ booleanContext ++ expectedTokens "Value : constant Condition_Result := Condition_Model (Text, Context, Position, Initial_Flow (Context), State.Array_Names.Values, Catalog => Catalog); begin (Value.After, Value.Reads)", [])
  initializerSpec : functionHeader "boolean_initializer" ";" tokens =
    some (booleanSignature ++ expectedTokens "with Global => null," ++ booleanPre ++ expectedTokens "Post => (Runtime =>" ++ booleanBound "boolean_initializer" ++
      expectedTokens ", Static => Boolean_Initializer'Result = Boolean_Initializer_Model (Text, State, Position, Mask_First, Mask_After, Catalog))")
  initializerHeader : functionHeader "boolean_initializer" "is" tokens = some booleanSignature
  initializerBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_initializer" tokens =
    some (booleanContext ++ expectedTokens "Value : Condition_Result (State.Scalar_Names.Count); begin Read_Condition_Into" ++
      expectedTokens "(Text, Context, Position, Initial_Flow (Context), Value, State.Array_Names.Values, Catalog => Catalog); return (Value.After, Value.Reads); end Boolean_Initializer;")

abbrev ModelReader := Source → ParseContext → Nat → ActiveFlow → ArrayBindings.InitializerCells.Storage → Visibility.Catalog →
  ConditionResult × ScalarReadEffects.ReadEffect

abbrev InitializerResult := Nat × ScalarReadEffects.ReadEffect

def booleanModel (raw : ModelReader) (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (position first after : Nat) (catalog : Visibility.Catalog) : InitializerResult :=
  let value := raw text (initializationContext s first after) position (booleanDeclarationFacts s) cells catalog
  (value.1.after, value.2)

def booleanInitializer (raw : NativeBoolean.Reader) (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (position first after : Nat) (catalog : Visibility.Catalog) : InitializerResult :=
  let value := raw text (initializationContext s first after) position (booleanDeclarationFacts s) s.scalarNames.length cells catalog
  (value.1.after, value.2)

/-- The command's result discriminant comes from the pre-aggregate state's
scalar count. The verified native refinement compares the whole condition
result before the wrapper returns its cursor and complete read effect. -/
theorem boolean_refines {model : ModelReader} {read : NativeBoolean.Reader} {text s cells position first after catalog}
    (same : read text (initializationContext s first after) position (booleanDeclarationFacts s) s.scalarNames.length cells catalog =
      model text (initializationContext s first after) position (booleanDeclarationFacts s) cells catalog) :
    booleanInitializer read text s cells position first after catalog = booleanModel model text s cells position first after catalog :=
  congrArg (fun v => (v.1.after, v.2)) same

def integerRaw (read : NativeInteger.Reader) (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (position first after : Nat) (catalog : Visibility.Catalog) : NativeInteger.Operand :=
  let result := NativeInteger.initializer read text s cells position first after catalog
  NativeInteger.Operand.ofResult result

def object (readInteger : NativeInteger.Reader) (readBoolean : ModelReader) (text : Source) (s : ParserState)
    (cells : ArrayBindings.InitializerCells.Storage) (p : ArrayDeclarationParts) (arguments : Bool)
    (catalog : Visibility.Catalog) (first : Nat := arrayComponentsFirst text s p) : NativeArrayObjects.State :=
  if p.isBoolean then
    NativeArrayObjects.declaration text s cells p (decide (BooleanArrayDeclarationReady text s arguments p))
      (fun start => let value := booleanModel readBoolean text s cells start p.first p.after catalog
        booleanValue value.1 (DeclarationEffects.ofReads value.2)) first
  else
    NativeArrayObjects.declaration text s cells p (decide (ArrayDeclarationReady text s arguments p))
      (fun start => integerValue (integerRaw readInteger text s cells start p.first p.after catalog) p.componentBounds) first

theorem declaration_agrees {text s cells p ready} {left right : Nat → Option NativeArrayValues.Value}
    (same : ∀ start, (left start).bind usable = (right start).bind usable) :
    NativeArrayObjects.declaration text s cells p ready left = NativeArrayObjects.declaration text s cells p ready right := by
  unfold NativeArrayObjects.declaration
  rw [scan_agrees same]

private theorem declaration_supplied {text : Source} {s : ParserState} {cells : ArrayBindings.InitializerCells.Storage}
    {p : ArrayDeclarationParts} {ready : Bool} {read : Nat → Option NativeArrayValues.Value}
    (g : Mixed.Grammar text α) (check : Component α → Option β) (encode : β → Integer.Interval)
    (effects : Component α → DeclarationEffects) (bounded : p.position ≤ text.length + 1)
    (same : ready = true → arrayComponentsFirst text s p ≠ 0 →
      ∀ start, arrayComponentsFirst text s p ≤ start → start ≤ text.length + 1 →
        (read start).bind usable = (NativeArrayValues.supplied g check encode effects start).bind usable) :
    NativeArrayObjects.declaration text s cells p ready read =
      NativeArrayObjects.declaration text s cells p ready (NativeArrayValues.supplied g check encode effects) := by
  unfold NativeArrayObjects.declaration
  cases ready with
  | false => rfl
  | true => rw [scan_supplied g check encode effects _ _ _ (arrayComponentsFirst_bound _ _ _ bounded) (same rfl)]

attribute [local irreducible] fixedAfter scalarTypeAt arrayTypeAt ScalarExpression.ArrayGrammar.read

theorem headerPosition_bound (t : Source) (s : ParserState) : (arrayDeclarationParts t s).position ≤ t.length + 1 := by
  have endpoint : (arrayDeclarationParts t s).position = fixedAfter t (fixedAfter t (arrayDeclarationParts t s).typeAfter ":=" false) "(" false := rfl
  rw [endpoint]
  exact fixedAfter_result_bound t _ "(" false (by decide)

/-- Component readers see the same source declaration state for every slot.
The native declaration updates the accumulating interval pool and validity
observation. The two reached-reader projections below therefore imply the full result on every
path, including a later component or delimiter failure. -/
theorem source {ri rb} (file : OriginalFile) (arguments : Bool) (s : ParserState) (before : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) (catalog : Visibility.Catalog)
    (integers : let p := arrayDeclarationParts file.prefixBytes s
      let caller := scope.caller ctx before
      ArrayDeclarationReady file.prefixBytes s arguments p → arrayComponentsFirst file.prefixBytes s p ≠ 0 →
      ∀ start, arrayComponentsFirst file.prefixBytes s p ≤ start → start ≤ file.prefixBytes.length + 1 →
        integerRaw ri file.prefixBytes s before.cells start p.first p.after catalog =
        NativeInteger.Operand.fromSource caller (Mixed.checkInteger (arrayComponentGrammar s p g.integers) caller
          (scope.earlier (Packages.initialState ctx.schema)) start (initializerFlow s p.first p.after before.cells)))
    (booleans : let p := arrayDeclarationParts file.prefixBytes s
      BooleanArrayDeclarationReady file.prefixBytes s arguments p → arrayComponentsFirst file.prefixBytes s p ≠ 0 →
      ∀ start, arrayComponentsFirst file.prefixBytes s p ≤ start → start ≤ file.prefixBytes.length + 1 →
        let value := booleanModel rb file.prefixBytes s before.cells start p.first p.after catalog
        let checked := Mixed.checkBoolean (arrayBooleanGrammar s p g.booleans) (scope.caller ctx before)
          (scope.earlier (Packages.initialState ctx.schema)) start (initializerFlow s p.first p.after before.cells)
        (value.1, DeclarationEffects.ofReads value.2) = (NativeBoolean.cursor checked, NativeBoolean.effects checked)) :
    object ri rb file.prefixBytes s before.cells (arrayDeclarationParts file.prefixBytes s) arguments catalog =
      NativeArrayObjects.project (NativeArrayObjects.readingState file s before.cells)
        (readArrayDeclaration file arguments s before ctx scope g.integers g.booleans) := by
  refine Eq.trans ?_ (NativeArrayObjects.projected file arguments s before ctx scope g)
  have bounded := headerPosition_bound file.prefixBytes s
  unfold object
  split
  · apply declaration_supplied _ _ _ _ bounded
    intro passed first start lower within
    have observed := booleans (of_decide_eq_true passed) first start lower within
    exact (congrArg (fun value : Nat × DeclarationEffects => (booleanValue value.1 value.2).bind usable)
      observed).trans (boolean_operand _ _ _ _ _)
  · apply declaration_supplied _ _ _ _ bounded
    intro passed first start lower within
    rw [integers (of_decide_eq_true passed) first start lower within]
    exact integer_operand _ _ _ _ _ _

/-- At a successful object step the physical result is the component store
available to the next initializer. Other object declarations preserve it. -/
theorem nextCells (file : OriginalFile) (s : ParserState) (before : Facts) (ctx : EntryContext) (scope : Scope)
    (r : StoredObject) :
    (r.after file s scope ctx before).cells = match r with
      | .array array => (NativeArrayObjects.readingState file s before.cells array).cells
      | _ => before.cells := by
  cases r with
  | integer | boolean => rfl
  | text k value => cases k <;> rfl
  | array r => cases r <;> rfl

end Silver.ScalarFunctions.Initializers.NativeArrayReads
