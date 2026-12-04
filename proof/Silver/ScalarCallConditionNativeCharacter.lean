module

public import Silver.ScalarCallConditionNativeRelationModel
public import Silver.ScalarOutputCharacterReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects SourceBridge
open ScalarExpression.Native (FullResult)

structure CharacterBody where
  left : ModelPosition
  right : ModelPosition
  reads : UnionBody

def characterBody : CharacterBody := ⟨.entry, .afterComparison, modelUnionBody⟩

def characterRead (position : ModelPosition) : List String :=
  expectedTokens "Character_At (Text," ++ position.render ++
  expectedTokens ", Context.Names, Context.Scalar_Names, Context.Array_Names, Initials, Context.Elaborating, Facts, Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog, Policy => Policy)"

def CharacterBody.render (body : CharacterBody) : List String :=
  expectedTokens "declare Left : constant Value_Result :=" ++ characterRead body.left ++
  expectedTokens "; Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After); Right : constant Value_Result := (if Operator.After = 0 then Invalid_Value else" ++
  characterRead body.right ++
  expectedTokens "); begin (if Left.After = 0 or else Operator.After = 0 or else Right.After <= Position or else not (Left.Nonliteral_Seen or else Right.Nonliteral_Seen) then (Count => Facts.Count, After => 0, Reads => Scalar_Expressions.No_Reads, When_True => (Facts with delta Path => Paths.Empty_Context), When_False => (Facts with delta Path => Paths.Empty_Context)) else (Count => Facts.Count, After => Right.After, Reads =>" ++
  dottedReads body.reads ++ expectedTokens ", When_True => Facts, When_False => Facts))"

def CharacterBody.fromReader (body : CharacterBody) (text : Source) (reader : Nat → NativeText.Atom)
    (p : Nat) (facts : ActiveFlow) : Result :=
  let left := reader (body.left.eval p 0 0)
  let operator := comparisonAt text left.after
  let right := if operator.after = 0 then NativeText.ImageAtom.invalidAtom
    else reader (body.right.eval p 0 operator.after)
  if left.after = 0 ∨ operator.after = 0 ∨ right.after ≤ p ∨ !(left.nonliteralSeen || right.nonliteralSeen) then
    invalid facts
  else ⟨facts.count, ⟨right.after, facts, facts⟩, body.reads.eval left.reads right.reads⟩

/-- Character_At sees the original execution context and the integer reader
for this invocation, including its array cells, catalogue, mask and watch. -/
def CharacterBody.eval (body : CharacterBody) (integer : Frame → ActiveFlow → Nat → FullResult) : Relation :=
  fun frame p facts => body.fromReader frame.text
    (NativeText.CharacterAtom.read frame.text frame.context (integer frame facts)) p facts

def characterHeader := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Condition_Result"

def characterSpec := characterHeader ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After) and then Valid_Flow (Context, Facts) and then Position <= Text'Last + 1, Post => (Runtime => Valid_Condition (Context, Character_Condition'Result) and then (Character_Condition'Result.After = 0 or else Character_Condition'Result.After in Position + 1 .. Text'Last + 1), Static => Valid_Result_Reads (Catalog, Policy.Watch, Character_Condition'Result.After, Character_Condition'Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 24)"

structure CharacterChecked (tokens : List String) : Prop where
  declaration : functionHeader "character_condition" ";" tokens = some characterSpec
  implementation : functionHeader "character_condition" "is" tokens = some characterHeader
  body : Source.expressionBody "character_condition" tokens = some characterBody.render

/-- The two full character reads are executed at the selected cursors. Both
outcomes of an accepted comparison preserve the entry flow. -/
theorem character_selection (integer : Frame → ActiveFlow → Nat → FullResult) (frame : Frame) (p : Nat)
    (facts : ActiveFlow) :
    let read := NativeText.CharacterAtom.read frame.text frame.context (integer frame facts)
    let left := read p
    let op := comparisonAt frame.text left.after
    let right := if op.after = 0 then NativeText.ImageAtom.invalidAtom else read op.after
    characterBody.eval integer frame p facts =
      if left.after = 0 ∨ op.after = 0 ∨ right.after ≤ p ∨ !(left.nonliteralSeen || right.nonliteralSeen) then
        invalid facts
      else ⟨facts.count, ⟨right.after, facts, facts⟩, unionReads left.reads right.reads⟩ := by
  simp only [CharacterBody.eval, CharacterBody.fromReader, characterBody, ModelPosition.eval, model_union_reads]
  split <;> rename_i guard <;> simp only [guard, ↓reduceIte]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
