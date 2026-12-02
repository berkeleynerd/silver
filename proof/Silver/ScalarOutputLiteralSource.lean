module

public import Silver.ComposeEvaluation
public import Silver.ScalarOutputTextLoop
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.LiteralSource
open Compose SourceBridge ScalarReadEffects

/-- Literal decoding has no user-function reads on success or failure. -/
def read (text : Source) (position : Nat) : Atom := ⟨literalAt text position, noReads⟩

theorem value_projection (text : Source) (position : Nat) :
    (read text position).toValueResult = literalAt text position := rfl

theorem reads_empty (text : Source) (position : Nat) :
    (read text position).reads = noReads := rfl

/-- Preserve the typed literal-decoding tree and attach its empty effect to
the successful aggregate. Invalid_Value has the same empty effect. -/
def modelTokens : List String :=
  Expressions.literalBody.render.takeWhile (· != "first_index") ++
  expectedTokens "Reads => Scalar_Expressions.No_Reads," ++
  Expressions.literalBody.render.dropWhile (· != "first_index")

def header : List String := expectedTokens "(Text : String; Position : Literal_Position) return Value_Result"

def specification : List String := header ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1, Post => (Static => Literal_At'Result.Value_First <= Text'Last + 1 and then (Literal_At'Result.After = 0 or else Literal_At'Result.After in Position + 1 .. Text'Last + 1) and then not Literal_At'Result.Dynamic_Seen and then Literal_At'Result.Reference = 0 and then (Literal_At'Result = (" ++
  modelTokens ++ expectedTokens ")))"

def bodyTokens : List String := expectedTokens
  "Next : Cursor; Length : Capacity_Value; Matched : Boolean; begin if Position = 0 then return Invalid_Value; end if; Next := Position; Match_Sized_Literal (Text, Next, Matched, Length); if not Matched then return Invalid_Value; end if; return (After => Next, Value_First => Position + 1, Minimum_Length => Length, Static_Length => Length, Dynamic_Seen => False, Nonliteral_Seen => False, Empty_Value => False, Reference => 0, Operands => 1, Reads => Scalar_Expressions.No_Reads, First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (Scalars.Value (Length))); end Literal_At;"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "literal_at" ";" tokens = some specification
  implementation : functionHeader "literal_at" "is" tokens = some header
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "literal_at" tokens = some bodyTokens

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.LiteralSource
