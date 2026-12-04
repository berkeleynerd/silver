module

public import Silver.ScalarCallMixedPrimaries

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed

/-- Substituting a complete child reader only requires its source readings
at the cursors reached in this expression. A group or actual moves forward. -/
def Grammar.IncludesFrom {text : Source} (old new : Grammar text α) (lower : Nat) : Prop :=
  ∀ {p value}, lower ≤ p → p ≤ text.length + 1 → old.At p value → new.At p value

def InputsIncludeFrom {text : Source} (old new : InputGrammar text ReadExpression) (lower : Nat) : Prop :=
  ∀ {f p value}, lower ≤ p → p ≤ text.length + 1 → old.At f p value → new.At f p value

theorem TailAt.replace {text : Source} {operators : OperatorGrammar text σ} {old new : Grammar text α}
    {applyOp : σ → α → α → α} {left result : Parsed α} {lower : Nat}
    (operands : old.IncludesFrom new lower) (syntaxAt : TailAt operators old applyOp left result)
    (start : lower ≤ left.after) (bound : left.after ≤ text.length + 1) :
    TailAt operators new applyOp left result := by
  induction syntaxAt with
  | stop absent => exact .stop absent
  | next token value _ ih =>
    have gap := operators.bounds bound token
    have extent := old.bounds gap.2 value
    exact .next token (operands (by omega) gap.2 value) (ih (by dsimp only [Parsed.binary]; omega) extent.2)

theorem chain_includes {text : Source} {tokens : OperatorGrammar text σ} {a b x y : Grammar text α}
    {applyOp : σ → α → α → α} {lower} (head : a.IncludesFrom b lower) (more : x.IncludesFrom y lower) :
    (chain tokens a x applyOp).IncludesFrom (chain tokens b y applyOp) lower := by
  rintro p result start bound ⟨v, first, tail⟩
  have extent := a.bounds bound first
  exact ⟨v, head start bound first, tail.replace more (by omega) extent.2⟩

theorem groups_include {text : Source} {a b x y : Grammar text α} {group : α → α} {lower}
    (atom : a.IncludesFrom b lower) (inside : x.IncludesFrom y (lower + 1)) :
    (groups a x group).IncludesFrom (groups b y group) lower := by
  intro p value start bound source
  cases source with
  | atom absent original => exact .atom absent (atom start bound original)
  | grouped openAt original closeAt =>
    have span := symbol_extent bound openAt
    exact .grouped openAt (inside (by omega) span.2 original) closeAt

theorem factors_include {text : Source} {a b : Grammar text IntegerOperand} {lower} (primary : a.IncludesFrom b lower) :
    (factors a).IncludesFrom (factors b) lower := by
  intro p value start bound source
  cases source with
  | primary absent original => exact .primary absent (primary start bound original)
  | absolute word original =>
    have trivia := ScalarExpression.skip_bounds text p bound
    have span := word.bounds
    exact .absolute word (primary (by omega) span.2 original)

theorem signed_include {text : Source} {a b : Grammar text IntegerOperand} {lower sign} (term : a.IncludesFrom b lower) :
    (signedTerms a sign).IncludesFrom (signedTerms b sign) lower := by
  intro p value start bound source
  have trivia := ScalarExpression.skip_bounds text p bound
  cases source with
  | ordinary nz valid noSign original =>
    exact .ordinary nz valid noSign (term (by omega) trivia.2 original)
  | minimum nz valid literal => exact .minimum nz valid literal
  | signed nz valid sign absent original =>
    have after := ScalarExpression.skip_bounds text (ScalarExpression.skip text p + 1) (by omega)
    exact .signed nz valid sign absent (term (by omega) after.2 original)

theorem integers_include {text : Source} {a b : Grammar text IntegerOperand} {lower sign} (primary : a.IncludesFrom b lower) :
    (integers a sign).IncludesFrom (integers b sign) lower := by
  have term : (terms a).IncludesFrom (terms b) lower := chain_includes (factors_include primary) (factors_include primary)
  intro p result started bounded original
  exact chain_includes (tokens := integerOperators text .adding) (applyOp := IntegerOperand.binary)
    (signed_include (sign := sign) term) term started bounded original

theorem primaries_include {file : OriginalFile} {ctx catalog mask selectCall a b kind lower}
    {x y : Grammar file.prefixBytes (ScalarTerm kind)} (calls : InputsIncludeFrom a b (lower + 1))
    (leaf : x.IncludesFrom y lower) :
    (primaries file ctx catalog mask selectCall a kind x).IncludesFrom (primaries file ctx catalog mask selectCall b kind y) lower := by
  intro p value start bound source
  cases source with
  | leaf hidden ordinary => exact .leaf hidden (leaf start bound ordinary)
  | call selected original =>
    apply PrimaryAt.call selected
    apply original.with_payloads
    intro arg member
    have extent := original.payload_range bound member
    apply calls _ _ (original.payloads arg member)
    · omega
    · change arg.selection.payloadFirst ≤ file.text.bytes.length + 1
      omega

theorem nestedStep_includes {file : OriginalFile} {ctx catalog mask base a b lower}
    (calls : InputsIncludeFrom a b (lower + 1)) :
    InputsIncludeFrom (nestedStep file ctx catalog mask base a) (nestedStep file ctx catalog mask base b) lower := by
  intro formal p value start bound source
  cases source with
  | leaf hidden ordinary => exact .leaf hidden ordinary
  | call scalar original =>
    apply NestedInputAt.call scalar
    apply original.with_payloads
    intro arg member
    have extent := original.payload_range bound member
    apply calls _ _ (original.payloads arg member)
    · omega
    · change arg.selection.payloadFirst ≤ file.text.bytes.length + 1
      omega

end Silver.ScalarFunctions.Occurrence.Mixed
