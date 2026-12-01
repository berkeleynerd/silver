module

public import Silver.ScalarOutputIndexedAtom
public import Silver.ProcedureNameTraceTraversal

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.CharacterAtom
open Compose Predicate ScalarReadEffects ScalarExpression.Native SourceBridge

def simple (after : Nat) (named : Bool) (target : Nat := 0) : Atom :=
  ⟨characterValue after named target, noReads⟩

def close (text : Source) (v : Atom) : Atom :=
  let after := fixedAfter text v.after ")" false
  {v with after, reads := if after = 0 then noReads else v.reads}

def leaf (text : Source) (ctx : ParseContext) (integer : Nat → FullResult) (p : Nat) : Atom :=
  let h := IndexedAtom.headAt text ctx p
  let quoted := characterLiteralAfter text h.first
  if quoted ≠ 0 then simple quoted false
  else if h.target ≠ 0 ∧ h.info.isCharacter = true ∧ ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0 then
    simple h.after true h.target
  else IndexedAtom.read text ctx p true integer

/-- Character_At keeps the inner value and replaces its cursor at each close.
An invalid close clears the read effect, including its watched bit. -/
def read (text : Source) (ctx : ParseContext) (integer : Nat → FullResult) (p : Nat) : Atom :=
  let opening := fixedAfter text (skipAt text p) "(" false
  if opening ≠ 0 then
    if _growth : text.length + 1 - opening < text.length + 1 - p then
      close text (read text ctx integer opening)
    else ImageAtom.invalidAtom
  else leaf text ctx integer p
termination_by text.length + 1 - p

/-- The source's cursor variant holds for every bounded native invocation. -/
theorem read_step (text : Source) (ctx : ParseContext) (integer : Nat → FullResult) (p : Nat)
    (bounded : p ≤ text.length + 1) :
    let opening := fixedAfter text p "(" false
    read text ctx integer p = if opening ≠ 0 then close text (read text ctx integer opening)
      else leaf text ctx integer p := by
  rw [read]
  simp only [fixedAfter_skipped bounded]
  split
  · rename_i entered
    have adv := Expressions.model_fixed_advances text p "(" false bounded (by decide) entered
    have last := fixedAfter_result_bound text p "(" false (by decide)
    rw [dite_eq_left (by omega)]
  · rfl

def header :=
  expectedTokens "(Text : String; Position : Literal_Position; Names : Binding_Environment; Scalar_Names : Scalar_Expressions.Environment;" ++
  expectedTokens "Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata; Initials : Array_Bindings.Element_Array :=" ++
  expectedTokens "Array_Bindings.Empty_Values; Elaborating : Boolean := False; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count :" ++
  expectedTokens "Scalar_Expressions.Binding_Count := 0; Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog :=" ++
  expectedTokens "No_Functions; Policy : Input_Policy := Ordinary_Input) return Value_Result"

def simpleTokens (named : Bool) : List String :=
  expectedTokens "return (After =>" ++ [if named then "after" else "quoted"] ++
  expectedTokens ", Value_First => 0, Minimum_Length => 1, Static_Length => 1, Dynamic_Seen => False, Nonliteral_Seen =>" ++
  [if named then "true" else "false"] ++ expectedTokens ", Empty_Value => False, Reference =>" ++ [if named then "target" else "0"] ++
  expectedTokens ", Operands => 1, Reads => Scalar_Expressions.No_Reads, First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (1));"

def bodyTokens :=
  expectedTokens "First : constant Literal_Position := Skip_At (Text, Position); Quoted : constant Literal_Position := Character_Literal_After (Text, First);" ++
  expectedTokens "After : constant Literal_Position := Name_After (Text, First); Target : constant Binding_Count := Lookup_Name (Text, Names, First, After);" ++
  expectedTokens "Open_After : constant Literal_Position := Take_Token (Text, First, Left_Parenthesis); Value : Value_Result; begin if Open_After /= 0 then" ++
  expectedTokens "Value := Character_At (Text, Open_After, Names, Scalar_Names, Arrays, Initials, Elaborating, Facts, Declaration_Count," ++
  expectedTokens "Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy); Value.After := Take_Token (Text, Value.After, Right_Parenthesis);" ++
  expectedTokens "if Value.After = 0 then Value.Reads := Scalar_Expressions.No_Reads; end if; return Value; elsif Quoted /= 0 then" ++ simpleTokens false ++
  expectedTokens "elsif Target /= 0 and then Names.Items (Target).Is_Character and then Scalar_Expressions.Lookup (Text, Scalar_Names, First, After) = 0 then" ++
  simpleTokens true ++ expectedTokens "else return Indexed_At (Text, Position, Names, Scalar_Names, Arrays, Initials, Elaborating, True, 1, Facts," ++
  expectedTokens "Declaration_Count, Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy); end if; end Character_At;"

structure Checked (tokens : List String) : Prop where
  header : functionHeader "character_at" "is" tokens = some CharacterAtom.header
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "character_at" tokens = some bodyTokens

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.CharacterAtom
