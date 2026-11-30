module

public import Silver.ScalarExpressionBounds

@[expose] public section

namespace Silver.ScalarExpression

/-- A source derivation has a finite grouping depth. The declarative leaves
refer only to independent integer-literal and name syntax. -/
def syntaxDepth (text : Source) (names : Environment) (maskFirst maskAfter : Nat) :
    Nat → Bool → Nat → Parsed → Prop := fun depth =>
  Precedence.nestedDepth (Mode := Unit) text (fun _ _ => AtomAt text names maskFirst maskAfter false) depth ()

def SyntaxAt (text : Source) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (position : Nat) (value : Parsed) : Prop :=
  ∃ depth, syntaxDepth text names maskFirst maskAfter depth allowSign position value

abbrev ExpressionAt (text : Source) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (position : Nat) (expression : Integer.Expr) (finish : Nat) : Prop :=
  SyntaxAt text names maskFirst maskAfter allowSign position ⟨finish, expression⟩

end Silver.ScalarExpression
