module

public import Silver.ScalarExpressionGrammar

@[expose] public section

namespace Silver.ScalarExpression

private theorem depth_bounds (text : Source) (names : Environment) (maskFirst maskAfter depth : Nat) :
    ∀ sign, Precedence.SourceBounds text (syntaxDepth text names maskFirst maskAfter depth sign) := by
  induction depth with
  | zero => intro _ _ _ _ source; cases source
  | succ depth ih =>
    intro sign
    exact Precedence.ExpressionAt.bounds (Precedence.PrimaryAt.bounds
      (fun _ _ bound source => atom_bounds bound (atom_complete bound source)) (ih true)) sign

private theorem parseFuel_depth (text : Source) (names : Environment) (maskFirst maskAfter fuel : Nat) :
    ∀ sign, Precedence.ReaderSound text (fun p => parseFuel fuel text p names maskFirst maskAfter sign)
      (syntaxDepth text names maskFirst maskAfter fuel sign) := by
  induction fuel with
  | zero => intro _ _ _ _ source; cases source
  | succ fuel ih =>
    intro sign
    exact Precedence.readExpression_sound (Precedence.readPrimary_sound
      (fun _ _ bound source => atom_sound bound source) (ih true)) sign

theorem parseFuel_sound {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseFuel fuel text position names maskFirst maskAfter allowSign = some value) :
    SyntaxAt text names maskFirst maskAfter allowSign position value :=
  ⟨fuel, parseFuel_depth text names maskFirst maskAfter fuel allowSign _ _ bound found⟩

theorem syntax_bounds {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (bound : position ≤ text.length + 1)
    (parsed : SyntaxAt text names maskFirst maskAfter allowSign position value) :
    0 < position ∧ position < value.after ∧ value.after ≤ text.length + 1 := by
  obtain ⟨depth, parsed⟩ := parsed
  have bounds := depth_bounds text names maskFirst maskAfter depth allowSign _ _ bound parsed
  cases depth with
  | zero => cases parsed
  | succ depth =>
    have nonzero := (Precedence.ExpressionAt.start parsed).1
    have positive : position ≠ 0 := by intro zero; simp [skip, zero] at nonzero
    exact ⟨by omega, bounds⟩

theorem parseFuel_complete {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (parsed : SyntaxAt text names maskFirst maskAfter allowSign position value)
    (fuel : Nat) (bound : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    parseFuel fuel text position names maskFirst maskAfter allowSign = some value := by
  induction fuel generalizing position allowSign value with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨depth, source⟩ := parsed
    cases depth with
    | zero => cases source
    | succ depth =>
      apply Precedence.ExpressionAt.complete (lower := position)
        (Precedence.PrimaryAt.complete (fun _ _ _ bounded leaf => atom_complete bounded leaf)
          (fun p v later bounded child => ih ⟨depth, child⟩ bounded (by omega)))
        (Precedence.PrimaryAt.bounds (fun _ _ bounded leaf => atom_bounds bounded (atom_complete bounded leaf))
          (depth_bounds text names maskFirst maskAfter depth true))
        allowSign position value (Nat.le_refl _) bound source

end Silver.ScalarExpression
