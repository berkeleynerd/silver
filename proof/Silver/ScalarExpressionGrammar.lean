module

public import Silver.ScalarExpressionBounds

@[expose] public section

namespace Silver.ScalarExpression

/-- A source derivation has a finite grouping depth. The declarative leaves
refer only to independent integer-literal and name syntax. -/
def syntaxDepth (text : Source) (names : Environment) (maskFirst maskAfter : Nat) :
    Nat → Bool → Nat → Parsed → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => Precedence.ExpressionAt text (Precedence.PrimaryAt text
      (AtomAt text names maskFirst maskAfter false) (syntaxDepth text names maskFirst maskAfter depth true))

def SyntaxAt (text : Source) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (position : Nat) (value : Parsed) : Prop :=
  ∃ depth, syntaxDepth text names maskFirst maskAfter depth allowSign position value

abbrev ExpressionAt (text : Source) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (position : Nat) (expression : Integer.Expr) (finish : Nat) : Prop :=
  SyntaxAt text names maskFirst maskAfter allowSign position ⟨finish, expression⟩

end Silver.ScalarExpression
