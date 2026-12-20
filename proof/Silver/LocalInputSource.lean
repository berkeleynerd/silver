module

public import Silver.LocalInputSourceMeaning
public import Silver.LexicalSourceBridge

@[expose] public section

namespace Silver.LocalInput.Scanner.Native

/-- The same checked lexical definitions, including recursive decimal
and sized literal equations, apply to the input reader's four executable
contracts. This source check is independent of the callee interpretation. -/
structure Checked : Prop extends Rendered where
  lexical : Silver.Lexical.SourceBridge.CheckedSource

theorem checked : Checked := ⟨rendered, Silver.Lexical.SourceBridge.checked_source⟩

theorem correspondence :
    Checked ∧ Nonempty Library ∧
    (∀ c t, Names.ValidText t → ∀ s, plan.readEvent (helpers c t) t.length s = erase (readEvent t s) ∧
      plan.step casesTable (helpers c t) t s = step t s) ∧
    ∀ c t, analyze c t = Scanner.analyze t.bytes ∧
      ((analyze c t).1 = true ↔ ∃ p, Reading t.bytes p) ∧
      ((analyze c t).2 = true ↔ ∃ p, Reading t.bytes p ∧ p.body.outputs = true) :=
  ⟨checked, ⟨concrete⟩, event_eq, fun c t => ⟨analyze_eq c t, accepted c t, output c t⟩⟩

end Silver.LocalInput.Scanner.Native
