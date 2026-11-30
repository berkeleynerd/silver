module

public import Silver.ScalarArrayGrammarSyntax

@[expose] public section

/-! Changing the array read mode preserves the complete original syntax of a
successful restricted reading. The component's subscript retains its own
`noElements` mode. Rechecking the expression with all elements gives exactly
the same checked result, including every source cursor and scalar interval. -/
namespace Silver.ScalarExpression

namespace Precedence

private theorem TailAt.mapOperand {text level A B left value}
    (map : ∀ {p v}, A p v → B p v) (reading : TailAt text level A left value) : TailAt text level B left value := by
  induction reading with
  | stop stop => exact .stop stop
  | next token item combined _ tail => exact .next token (map item) combined tail

theorem ExpressionAt.mapPrimary {text P Q sign p v} (map : ∀ {p v}, P p v → Q p v)
    (reading : ExpressionAt text P sign p v) : ExpressionAt text Q sign p v := by
  have factor {p v} (source : FactorAt text P p v) : FactorAt text Q p v := by
    cases source with
    | primary absent value => exact .primary absent (map value)
    | absolute word value => exact .absolute word (map value)
  have term {p v} (source : TermAt text P p v) : TermAt text Q p v := by
    cases source with
    | term head tail => exact .term (factor head) (tail.mapOperand factor)
  cases reading with
  | expression head tail =>
    refine .expression ?_ (tail.mapOperand term)
    cases head with
    | ordinary first range noSign item => exact .ordinary first range noSign (term item)
    | minimum first range sign number stop => exact .minimum first range sign number stop
    | signed first range sign ordinary item => exact .signed first range sign ordinary (term item)

end Precedence
namespace ArrayGrammar

private theorem TableAtomAt.enableAll {text names arrays maskFirst maskAfter Child mode p v}
    (reading : TableAtomAt text names arrays maskFirst maskAfter Child mode p v) :
    TableAtomAt text names arrays maskFirst maskAfter Child .allElements p v := by
  cases reading with
  | ordinary first range atom => exact .ordinary first range atom
  | shape first range absent shape => exact .shape first range absent shape
  | indexed first range absent notSign noNumber spelling visible unmasked target found kind _ _ opened child closed later =>
    exact .indexed first range absent notSign noNumber spelling visible unmasked target found kind (by decide)
      (fun h => nomatch h) opened child closed later

theorem SourceAt.enableAll {text names arrays maskFirst maskAfter mode sign p v}
    (reading : SourceAt text names arrays maskFirst maskAfter mode sign p v) :
    SourceAt text names arrays maskFirst maskAfter .allElements sign p v := by
  obtain ⟨depth, source⟩ := reading
  refine ⟨depth, ?_⟩
  induction depth generalizing mode sign p v with
  | zero => exact False.elim source
  | succ depth ih =>
    apply Precedence.ExpressionAt.mapPrimary _ source
    intro position value primary
    cases primary with
    | atom opening leaf => exact .atom opening leaf.enableAll
    | grouped opening child closing => exact .grouped opening (ih child) closing

theorem At.enableAll {text names position e result maskFirst maskAfter sign arrays initials elaborating mode}
    (reading : At text names position e result maskFirst maskAfter sign arrays initials elaborating mode) :
    At text names position e result maskFirst maskAfter sign arrays initials elaborating .allElements :=
  {reading with grammar := reading.source.enableAll.canonical reading.positionBound}

theorem read_past_end {text : Source} {position : Nat} (past : text.length < position)
    (names : Environment) (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (allowSign : Bool)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode) :
    read text position names arrays maskFirst maskAfter allowSign initials elaborating mode = invalid := by
  have empty : Cursor.remaining text position = [] := List.drop_eq_nil_of_le (by omega)
  have first : skip text position = text.length + 1 := by
    simp [skip, show position ≠ 0 by omega, Cursor.triviaPosition, empty, triviaEnd, Cursor.endPosition]
  simp [read, parseFuel, Precedence.readNested, Precedence.readExpression, Precedence.readSignedTerm, first, summarize]

theorem read_enableAll {text position names arrays maskFirst maskAfter allowSign initials elaborating mode}
    (accepted : (read text position names arrays maskFirst maskAfter allowSign initials elaborating mode).after ≠ 0) :
    read text position names arrays maskFirst maskAfter allowSign initials elaborating .allElements =
      read text position names arrays maskFirst maskAfter allowSign initials elaborating mode := by
  by_cases bounded : position ≤ text.length + 1
  · obtain ⟨_, witness⟩ := read_sound bounded accepted
    exact read_complete witness.enableAll
  · rw [read_past_end (by omega)] at accepted
    exact False.elim (accepted rfl)

theorem read_failed {text position names arrays maskFirst maskAfter allowSign initials elaborating mode}
    (failed : (read text position names arrays maskFirst maskAfter allowSign initials elaborating mode).after = 0) :
    read text position names arrays maskFirst maskAfter allowSign initials elaborating mode = invalid := by
  unfold read at failed ⊢
  cases source : parseFuel (text.length + 1) text position names arrays maskFirst maskAfter allowSign mode with
  | none => rfl
  | some value =>
    rw [source] at failed
    simp only [summarize] at failed ⊢
    split
    · rfl
    · rename_i allowed
      simp only [allowed, ↓reduceIte] at failed
      cases inferred : value.expression.infer (ArrayBindings.viewRanges arrays.items initials elaborating (ranges names)) with
      | none => rfl
      | some bounds =>
        simp only [inferred] at failed
        omega

end ArrayGrammar
end Silver.ScalarExpression
