module

public import Silver.SourceDeclarations
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.ElabRules
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Lean.Meta.Tactic.Apply

public section

namespace Silver.SourceBridge

/-- Separate literal representation, alphabet and lexer normalization. Each
premise is an ordinary equality over the complete character or token list. -/
theorem expectedTokens_of_characters (text : String) (characters : List Char)
    (tokens : List String) (source : text.toList = characters)
    (alphabet : characters.all Source.compilerCharacter = true)
    (lexed : Source.lexer (characters.length + 1) characters = some tokens) :
    expectedTokens text = tokens := by
  simp [expectedTokens, Source.lexLine, Source.compilerSource, source, alphabet, lexed]

end Silver.SourceBridge

open Lean Elab Tactic Meta

namespace Silver.SourceTokenNormalization

/-- Build an untrusted character-list candidate from the goal's literal. -/
private meta def charactersExpr (text : String) : Expr := Id.run do
  let char := mkConst ``Char
  let cons := mkApp (mkConst ``List.cons [Level.zero]) char
  let mut result := mkApp (mkConst ``List.nil [Level.zero]) char
  for c in text.toList.reverse do
    result := mkApp2 cons (toExpr c) result
  return result

/-- The kernel checks the complete literal-to-characters witness through
`String.toList_ofList`. The remaining alphabet and lexer equalities stay as
proof goals; this tactic does not accept any computed token equality. -/
elab "normalize_expected_tokens" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``Eq 3 do
    throwError "expected an expectedTokens equality"
  let arguments := target.getAppArgs
  let left := arguments[1]!
  let tokens := arguments[2]!
  let .app function text := left |
    throwError "expected an expectedTokens application"
  unless function.isConstOf ``Silver.SourceBridge.expectedTokens do
    throwError "expected an expectedTokens application"
  let .lit (.strVal literal) := text |
    throwError "expected a literal source string"
  let characters := charactersExpr literal
  let represented ← mkEq (mkApp (mkConst ``String.toList) text) characters
  let witness := mkApp (mkConst ``String.toList_ofList) characters
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] represented witness
  let proof := mkApp4 (mkConst ``Silver.SourceBridge.expectedTokens_of_characters)
    text characters tokens (mkConst name)
  replaceMainGoal (← (← getMainGoal).apply proof)

end Silver.SourceTokenNormalization
