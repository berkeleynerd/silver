module

public import Silver.ScalarOutputReaderSource

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.SignedSource
open SourceBridge Precedence

structure State where
  position : Nat
  first : Nat
  start : Nat
  number : ScalarLiteral.Result
  allowSign : Bool

structure Calls (Frame : Type) where
  skipAt : Source → Nat → Nat
  numeral : Source → Nat → ScalarLiteral.Result
  binaryAfter : Source → Nat → Level → Nat
  term : Frame → Source → Nat → FullResult
  literal : ScalarLiteral.Result → Bool → FullResult
  unary : FullResult → Nat → FullResult

inductive Test
  | zero | past | ordinary | disabled | negative | numberPresent | maxMagnitude | endOfProduct
  | orElse (left right : Test) | andThen (left right : Test)

def Test.render : Test → List String
  | .zero => ["first", "=", "0"]
  | .past => ["first", ">", "text", "'", "last"]
  | .ordinary => expectedTokens "Text (First) not in '+' | '-'"
  | .disabled => ["not", "allow_sign"]
  | .negative => expectedTokens "Text (First) = '-'"
  | .numberPresent => expectedTokens "Number.After /= 0"
  | .maxMagnitude => expectedTokens "Number.Value = Silver_Scalar_Literals.Max_Magnitude"
  | .endOfProduct => expectedTokens "Binary_After (Text, Skip_At (Text, Number.After), Multiplying) = 0"
  | .orElse left right => left.render ++ ["or", "else"] ++ right.render
  | .andThen left right => left.render ++ ["and", "then"] ++ right.render

def Test.eval (calls : Calls F) (text : Source) (s : State) : Test → Bool
  | .zero => decide (s.first = 0)
  | .past => decide (s.first > text.length)
  | .ordinary => !decide (AtLevel text s.first .adding)
  | .disabled => !s.allowSign
  | .negative => decide (Cursor.byteAt text s.first = 45)
  | .numberPresent => decide (s.number.after ≠ 0)
  | .maxMagnitude => decide (s.number.value = ScalarLiteral.maxMagnitude)
  | .endOfProduct => decide (calls.binaryAfter text (calls.skipAt text s.number.after) .multiplying = 0)
  | .orElse l r => l.eval calls text s || r.eval calls text s
  | .andThen l r => l.eval calls text s && r.eval calls text s

inductive Expr
  | invalid | firstTerm | minimum | signedTerm
  | choose (t : Test) (y n : Expr) | elseIf (t : Test) (y n : Expr)
  | first (next : Expr) | numeral (next : Expr) | group (next : Expr)

def Expr.elseTokens : Expr → List String
  | .elseIf .. => [] | _ => ["else"]

def termTokens (name : String) := ["read_term", "(", "text", ",", name] ++ passedNames ++ passedFrame ++ [")"]

def Expr.render : Expr → List String
  | .invalid => ["scalar_expressions", ".", "invalid"]
  | .firstTerm => termTokens "first"
  | .minimum => expectedTokens "Scalar_Expressions.Literal_Result (Number, True)"
  | .signedTerm => ["scalar_expressions", ".", "unary_result", "("] ++ termTokens "start" ++
      [",", "text", "(", "first", ")", ")"]
  | .choose t y n => ["if"] ++ t.render ++ ["then"] ++ y.render ++ n.elseTokens ++ n.render
  | .elseIf t y n => ["elsif"] ++ t.render ++ ["then"] ++ y.render ++ n.elseTokens ++ n.render
  | .first next => expectedTokens "declare First : constant Literal_Position := Skip_At (Text, Position); begin (" ++ next.render ++ [")"]
  | .numeral next => expectedTokens "declare Start : constant Literal_Position := Skip_At (Text, First + 1); Number : constant Silver_Scalar_Literals.Literal_Result := Silver_Scalar_Literals.Read_Integer (Text, Start); begin (" ++ next.render ++ [")"]
  | .group next => ["("] ++ next.render ++ [")"]

def Expr.eval (calls : Calls F) (f : F) (text : Source) (s : State) : Expr → FullResult
  | .invalid => fullInvalid
  | .firstTerm => calls.term f text s.first
  | .minimum => calls.literal s.number true
  | .signedTerm => calls.unary (calls.term f text s.start) (Cursor.byteAt text s.first)
  | .choose t y n | .elseIf t y n => if t.eval calls text s then y.eval calls f text s else n.eval calls f text s
  | .first next => next.eval calls f text {s with first := calls.skipAt text s.position}
  | .numeral next =>
      let position := calls.skipAt text (s.first + 1)
      next.eval calls f text {s with start := position, number := calls.numeral text position}
  | .group next => next.eval calls f text s

def implementation : Expr :=
  .first <| .choose (.orElse .zero .past) .invalid <|
    .elseIf .ordinary .firstTerm <| .elseIf .disabled .invalid <| .group <| .numeral <|
      .choose (.andThen (.andThen (.andThen .negative .numberPresent) .maxMagnitude) .endOfProduct) .minimum .signedTerm

def header := expectedTokens "(Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment; Mask_First, Mask_After : Literal_Position; Allow_Sign : Boolean; Arrays : Array_Bindings.Metadata; Initials : Array_Bindings.Element_Array; Elaborating : Boolean; Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count;" ++ executionFormals true

structure Checked (tokens : List String) : Prop where
  signature : functionHeader "read_signed_term" "is" tokens = some header
  body : qualifiedExpressionBody "read_signed_term" tokens = some implementation.render

theorem denotation (calls : Calls F) (f : F) (text : Source) (s : State) :
    implementation.eval calls f text s =
      let first := calls.skipAt text s.position
      if first = 0 ∨ first > text.length then fullInvalid
      else if ¬ AtLevel text first .adding then calls.term f text first
      else if !s.allowSign then fullInvalid else
        let start := calls.skipAt text (first + 1)
        let number := calls.numeral text start
        if Cursor.byteAt text first = 45 ∧ number.after ≠ 0 ∧ number.value = ScalarLiteral.maxMagnitude ∧
            calls.binaryAfter text (calls.skipAt text number.after) .multiplying = 0 then calls.literal number true
        else calls.unary (calls.term f text start) (Cursor.byteAt text first) := by
  simp [implementation, Expr.eval, Test.eval, and_assoc]

def modelCalls (primary : F → Source → Nat → FullResult) : Calls F where
  skipAt := skip
  numeral := ScalarLiteral.read
  binaryAfter := levelTokenEnd
  term := fun f text => term text (primary f text)
  literal := fullLiteralResult
  unary := fullUnaryResult

/-- The sole directly negative minimum requires the end of the multiplying
term. Every other sign applies to the complete term and its read mask. -/
theorem model (primary : F → Source → Nat → FullResult) (f : F) (text : Source) (s : State) :
    implementation.eval (modelCalls primary) f text s = OutputReader.signedTerm text (primary f text) s.position s.allowSign := by
  rw [denotation]
  rfl

end Silver.ScalarExpression.Native.OutputReader.SignedSource
