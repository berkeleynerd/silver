module

public import Silver.ScalarOutputCharacterAtom
public import Silver.ScalarOutputValueAtom

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.Contracts
open SourceBridge

/-! Complete forward contracts for the physical text atoms. The body checks
retain the interpreted readers, including the full read effect. These headers
also retain the separate runtime domain, static table agreement and termination
rank; they do not substitute for the compiler's native contract discharge. -/

inductive AtomHelper | indexed | character | image | value
  deriving DecidableEq

def AtomHelper.name : AtomHelper → String
  | .indexed => "indexed_at" | .character => "character_at"
  | .image => "image_at" | .value => "value_at"

def AtomHelper.header : AtomHelper → List String
  | .indexed => IndexedAtom.header | .character => CharacterAtom.header
  | .image => ImageAtom.header | .value => ValueAtom.header

def domain (contextFirst : Bool) : List String :=
  expectedTokens "with Global => null, Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
  (if contextFirst then expectedTokens "and then Context_First <= Text'Last + 1" else []) ++
  expectedTokens "and then Position <= Text'Last + 1 and then Valid_Names (Text, Names) and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After) and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names) and then Array_Bindings.Valid_Metadata (Text, Arrays), Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count) and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)), Post => (Runtime =>"

def result (helper : AtomHelper) : List String := [helper.name, "'", "result"]

def characterResult (r : List String) : List String :=
  r ++ expectedTokens ".Minimum_Length = 1 and then" ++ r ++ expectedTokens ".Static_Length = 1 and then not" ++
  r ++ expectedTokens ".Dynamic_Seen and then" ++ r ++ expectedTokens ".First_Index = Scalars.Singleton (1) and then" ++
  r ++ expectedTokens ".Last_Index = Scalars.Singleton (1)"

def AtomHelper.post : AtomHelper → List String
  | h@.indexed =>
      let r := result h
      r ++ expectedTokens ".Value_First <= Text'Last + 1 and then" ++ r ++ expectedTokens ".Reference <= Names.Count and then (" ++
      r ++ expectedTokens ".After = 0 or else (" ++ r ++ expectedTokens ".After in Position + 1 .. Text'Last + 1 and then" ++
      r ++ expectedTokens ".Operands > 0 and then (if Character_Element then" ++ characterResult r ++ expectedTokens "))), Static =>"
  | h@.character =>
      let r := result h
      r ++ expectedTokens ".Value_First <= Text'Last + 1 and then" ++ r ++ expectedTokens ".Reference <= Names.Count and then (" ++
      r ++ expectedTokens ".After = 0 or else (" ++ r ++ expectedTokens ".After in Position + 1 .. Text'Last + 1 and then" ++
      characterResult r ++ expectedTokens ")), Static =>"
  | h@.image =>
      let r := result h
      r ++ expectedTokens ".Value_First = 0 and then" ++ r ++ expectedTokens ".Reference = 0 and then (" ++
      r ++ expectedTokens ".After = 0 or else" ++ r ++ expectedTokens ".After in Position + 1 .. Text'Last + 1), Static => (if" ++
      r ++ expectedTokens ".After /= 0 then" ++ r ++ expectedTokens ".Operands = 1) and then"
  | h@.value =>
      let r := result h
      r ++ expectedTokens ".Value_First <= Text'Last + 1 and then" ++ r ++ expectedTokens ".Reference <= Names.Count and then (" ++
      r ++ expectedTokens ".After = 0 or else" ++ r ++ expectedTokens ".After in Position + 1 .. Text'Last + 1), Static => (if" ++
      r ++ expectedTokens ".After /= 0 then" ++ r ++ expectedTokens ".Operands > 0) and then"

def AtomHelper.rank : AtomHelper → String
  | .indexed | .image => "22" | .character => "23" | .value => "24"

def AtomHelper.specification (h : AtomHelper) : List String :=
  h.header ++ domain (h == .indexed || h == .value) ++ h.post ++
  expectedTokens "Valid_Result_Reads (Catalog, Policy.Watch," ++ result h ++ expectedTokens ".After," ++ result h ++
  expectedTokens ".Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases =>" ++ [h.rank, ")"]

def flowSpecification : List String :=
  ValueAtom.flowHeader ++
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
  expectedTokens "and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)" ++
  expectedTokens "and then Valid_Flow (Context, Facts) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)" ++
  expectedTokens "and then Position <= Text'Last + 1, Post => (Runtime => Read_String_In_Flow'Result.After = 0" ++
  expectedTokens "or else Read_String_In_Flow'Result.After in Position + 1 .. Text'Last + 1," ++
  expectedTokens "Static => Read_String_In_Flow'Result = Expression_At (Text, Position, Context.Names, Context.Scalar_Names," ++
  expectedTokens "Integer_Hidden => Context.Integer_Hidden or else Boolean_Hides_Integer (Text, Context.Boolean_Names)" ++
  expectedTokens "or else (Context.Mask_First /= 0 and then Name_Is (Text, Context.Mask_First, Context.Mask_After, Integer_Type_Word))," ++
  expectedTokens "Arrays => Context.Array_Names, Initials => Initials, Elaborating => Context.Elaborating," ++
  expectedTokens "Context_First => Context.Context_First, Facts => Facts, Declaration_Count => Context.Declaration_Count," ++
  expectedTokens "Exec_Context => Context, Catalog => Catalog, Policy => Policy)" ++
  expectedTokens "and then Valid_Result_Reads (Catalog, Policy.Watch, Read_String_In_Flow'Result.After, Read_String_In_Flow'Result.Reads))," ++
  expectedTokens "Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 28)"

structure Checked (tokens : List String) : Prop where
  indexed : IndexedAtom.Checked tokens
  character : CharacterAtom.Checked tokens
  image : ImageAtom.Checked tokens
  value : ValueAtom.Checked tokens
  declarations : ∀ h : AtomHelper, functionHeader h.name ";" tokens = some h.specification
  flowDeclaration : functionHeader "read_string_in_flow" ";" tokens = some flowSpecification

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.Contracts
