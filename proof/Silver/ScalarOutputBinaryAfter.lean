module

public import Silver.ScalarPrecedenceOperator
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.BinaryAfterSource
open Precedence Silver.SourceBridge

inductive Test | outside | adding | sign | star | exponent | slash | unequal | keyword

def Test.render : Test → List String
  | .outside => expectedTokens "Position = 0 or else Position > Text'Last"
  | .adding => expectedTokens "Level = Adding"
  | .sign => expectedTokens "Text (Position) in '+' | '-'"
  | .star => expectedTokens "Text (Position) = '*'"
  | .exponent => expectedTokens "Position < Text'Last and then Text (Position + 1) = '*'"
  | .slash => expectedTokens "Text (Position) = '/'"
  | .unequal => expectedTokens "Position < Text'Last and then Text (Position + 1) = '='"
  | .keyword => expectedTokens "After /= 0 and then (Name_Is (Text, Position, After, \"mod\") or else Name_Is (Text, Position, After, \"rem\"))"

def Test.eval (text : Source) (p after : Nat) (level : Level) : Test → Bool
  | .outside => decide (p = 0 ∨ text.length < p)
  | .adding => decide (level = .adding)
  | .sign => decide (Cursor.byteAt text p = 43 ∨ Cursor.byteAt text p = 45)
  | .star => decide (Cursor.byteAt text p = 42)
  | .exponent => decide (p < text.length ∧ Cursor.byteAt text (p + 1) = 42)
  | .slash => decide (Cursor.byteAt text p = 47)
  | .unequal => decide (p < text.length ∧ Cursor.byteAt text (p + 1) = 61)
  | .keyword => decide (after ≠ 0 ∧ (Named.nameIs text p after ("mod".toList.map Char.toNat) ∨
      Named.nameIs text p after ("rem".toList.map Char.toNat)))

inductive Expr
  | zero | next | after
  | branch (test : Test) (yes no : Expr) | following (test : Test) (yes no : Expr)
  | grouped (body : Expr) | name (body : Expr)

def Expr.render : Expr → List String
  | .zero => ["0"]
  | .next => expectedTokens "Position + 1"
  | .after => ["after"]
  | .branch test yes no => ["if"] ++ test.render ++ ["then"] ++ yes.render ++ renderElse no
  | .following test yes no => ["elsif"] ++ test.render ++ ["then"] ++ yes.render ++ renderElse no
  | .grouped body => ["("] ++ body.render ++ [")"]
  | .name body => expectedTokens "(declare After : constant Literal_Position := Name_After (Text, Position); begin (" ++
      body.render ++ [")", ")"]
where
  renderElse : Expr → List String
    | .following t y n => ["elsif"] ++ t.render ++ ["then"] ++ y.render ++ renderElse n
    | e => ["else"] ++ e.render

def Expr.eval (text : Source) (p after : Nat) (level : Level) : Expr → Nat
  | .zero => 0
  | .next => p + 1
  | .after => after
  | .branch test yes no | .following test yes no =>
    if test.eval text p after level then yes.eval text p after level else no.eval text p after level
  | .grouped body => body.eval text p after level
  | .name body => body.eval text p (nameAfter text p) level

def body : Expr :=
  .branch .outside .zero <| .following .adding (.grouped (.branch .sign .next .zero)) <|
    .following .star (.grouped (.branch .exponent .zero .next)) <|
    .following .slash (.grouped (.branch .unequal .zero .next)) (.name (.branch .keyword .after .zero))

def header := expectedTokens "(Text : String; Position : Literal_Position; Level : Precedence) return Literal_Position"

def contract := header ++ expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1, Post => Binary_After'Result = 0 or else (Position > 0 and then Binary_After'Result in Position + 1 .. Text'Last + 1)"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "binary_after" ";" tokens = some contract
  header : functionHeader "binary_after" "is" tokens = some BinaryAfterSource.header
  implementation : Source.expressionBody "binary_after" tokens = some body.render

theorem evaluation (text : Source) (p : Nat) (level : Level) : body.eval text p 0 level = levelTokenEnd text p level := by
  simp [body, Expr.eval, Test.eval, levelTokenEnd]

/-- A source-selected operator consumes exactly its complete terminal, including
both word operators. Zero covers an absent token and the excluded ** and /=. -/
theorem Checked.operator {tokens} (selected : Checked tokens) (text : Source) (p : Nat) (level : Level) :
    Source.expressionBody "binary_after" tokens = some body.render ∧
    body.eval text p 0 level = operatorAfter text p level ∧
    (body.eval text p 0 level = 0 ∨ 0 < p ∧ p < body.eval text p 0 level ∧ body.eval text p 0 level ≤ text.length + 1) := by
  rw [evaluation, levelTokenEnd_eq]
  refine ⟨selected.implementation, rfl, ?_⟩
  by_cases missing : operatorAfter text p level = 0
  · exact .inl missing
  · exact .inr (binaryToken_bounds (operatorAfter_sound missing).terminal)

end Silver.ScalarExpression.Native.OutputReader.BinaryAfterSource
