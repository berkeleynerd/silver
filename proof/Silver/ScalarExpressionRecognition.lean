module

public import Silver.ScalarExpressionGrammar

@[expose] public section

namespace Silver.ScalarExpression

private theorem atom_source_bounds (text : Source) (names : Environment) (maskFirst maskAfter : Nat) :
    Precedence.SourceBounds text (AtomAt text names maskFirst maskAfter false) :=
  fun _ _ bound source => atom_bounds bound (atom_complete bound source)

theorem parseFuel_sound {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseFuel fuel text position names maskFirst maskAfter allowSign = some value) :
    SyntaxAt text names maskFirst maskAfter allowSign position value :=
  ⟨fuel, Precedence.readNested_depth
    (fun _ _ _ _ _ _ _ bounded source => atom_sound bounded source) fuel () allowSign _ _ bound found⟩

theorem syntax_bounds {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (bound : position ≤ text.length + 1)
    (parsed : SyntaxAt text names maskFirst maskAfter allowSign position value) :
    0 < position ∧ position < value.after ∧ value.after ≤ text.length + 1 := by
  obtain ⟨depth, parsed⟩ := parsed
  exact ⟨Precedence.nestedDepth_start parsed,
    Precedence.nestedDepth_bounds (fun _ _ _ => atom_source_bounds text names maskFirst maskAfter)
      depth () allowSign _ _ bound parsed⟩

theorem parseFuel_complete {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (parsed : SyntaxAt text names maskFirst maskAfter allowSign position value)
    (fuel : Nat) (bound : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    parseFuel fuel text position names maskFirst maskAfter allowSign = some value := by
  obtain ⟨_, source⟩ := parsed
  exact Precedence.nestedDepth_complete
    (fun _ _ _ => atom_source_bounds text names maskFirst maskAfter)
    (fun _ _ _ _ _ _ _ _ _ _ bounded leaf => atom_complete bounded leaf)
    source fuel bound enough

end Silver.ScalarExpression
