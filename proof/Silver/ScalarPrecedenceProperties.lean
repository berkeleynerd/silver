module

public import Silver.ScalarPrecedenceGroups

@[expose] public section

/-! Lifting expression properties from typed primaries through the independent
source grammar. This visits both operands at every source-associated prefix. -/
namespace Silver.ScalarExpression.Precedence

structure ClosedProperty (P : Integer.Expr → Prop) : Prop where
  literal : ∀ n, P (.literal n)
  grouped : ∀ e, P e → P (.parenthesized e)
  absolute : ∀ e, P e → P (.absolute e)
  signed : ∀ value sign, P value.expression → P (unary value sign).expression
  binary : ∀ {left right result op}, P left.expression → P right.expression →
    ScalarExpression.binary left right op = some result → P result.expression

abbrev Satisfies (Syntax : Nat → Parsed → Prop) (P : Integer.Expr → Prop) : Prop :=
  ∀ p v, Syntax p v → P v.expression

theorem TailAt.preserves {text level Operand P left result} (closed : ClosedProperty P)
    (leaves : Satisfies Operand P) (reading : TailAt text level Operand left result)
    (initial : P left.expression) : P result.expression := by
  induction reading with
  | stop => exact initial
  | next _ right join _ ih => exact ih (closed.binary initial (leaves _ _ right) join)

theorem ExpressionAt.preserves {text Primary P} (closed : ClosedProperty P) (leaves : Satisfies Primary P)
    (sign : Bool) : Satisfies (ExpressionAt text Primary sign) P := by
  have factor : Satisfies (FactorAt text Primary) P := by
    intro _ _ found
    cases found with
    | primary _ child => exact leaves _ _ child
    | absolute _ child => exact closed.absolute _ (leaves _ _ child)
  have term : Satisfies (TermAt text Primary) P := by
    intro _ _ found
    cases found with
    | term head tail => exact tail.preserves closed factor (factor _ _ head)
  intro _ _ found
  cases found with
  | expression head tail =>
    apply tail.preserves closed term
    cases head with
    | ordinary _ _ _ item => exact term _ _ item
    | minimum => exact closed.literal _
    | signed _ _ _ _ item => exact closed.signed _ _ (term _ _ item)

theorem nestedDepth_preserves_modes {Mode : Type} {text : Source} {Atom : AtomGrammar Mode} {P : Mode → Integer.Expr → Prop}
    (closed : ∀ mode, ClosedProperty (P mode))
    (leaf : ∀ Child, (∀ m, Satisfies (Child m) (P m)) → ∀ m, Satisfies (Atom Child m) (P m))
    (depth : Nat) : ∀ mode sign, Satisfies (nestedDepth text Atom depth mode sign) (P mode) := by
  induction depth with
  | zero => intro _ _ _ _ found; cases found
  | succ depth ih =>
    intro mode sign
    apply ExpressionAt.preserves (closed mode) _ sign
    intro _ _ source
    cases source with
    | atom _ found => exact leaf _ (fun m => ih m true) mode _ _ found
    | grouped _ found _ => exact (closed mode).grouped _ (ih mode true _ _ found)

theorem nestedDepth_preserves {Mode : Type} {text : Source} {Atom : AtomGrammar Mode} {P}
    (closed : ClosedProperty P)
    (leaf : ∀ Child, (∀ m, Satisfies (Child m) P) → ∀ m, Satisfies (Atom Child m) P)
    (depth : Nat) : ∀ mode sign, Satisfies (nestedDepth text Atom depth mode sign) P :=
  nestedDepth_preserves_modes (fun _ => closed) leaf depth

end Silver.ScalarExpression.Precedence
