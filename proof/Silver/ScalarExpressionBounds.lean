module

public import Silver.ScalarExpression
public import Silver.ScalarPrecedenceGroups

@[expose] public section

namespace Silver.ScalarExpression

theorem parseFuel_bounds {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseFuel fuel text position names maskFirst maskAfter allowSign = some value) :
    position < value.after ∧ value.after ≤ text.length + 1 :=
  Precedence.readNested_bounds (fun _ _ _ _ _ _ bounded parsed => atom_bounds bounded parsed)
    fuel () allowSign position value bound found

theorem read_bounds {text : Source} {position maskFirst maskAfter : Nat} {names : Environment}
    {allowSign : Bool} (bound : position ≤ text.length + 1)
    (success : (read text position names maskFirst maskAfter allowSign).after ≠ 0) :
    position < (read text position names maskFirst maskAfter allowSign).after ∧
      (read text position names maskFirst maskAfter allowSign).after ≤ text.length + 1 ∧
      0 < (read text position names maskFirst maskAfter allowSign).operands ∧
      (read text position names maskFirst maskAfter allowSign).operands ≤ maxOperands := by
  obtain ⟨value, bounds, found, _, leafBound, _, result⟩ := summarize_success success
  have positions := parseFuel_bounds bound found
  simpa only [read, result] using
    And.intro positions.1 (And.intro positions.2 (And.intro (leaves_positive value.expression) leafBound))

end Silver.ScalarExpression
