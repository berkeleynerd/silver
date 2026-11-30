module

public import Silver.ScalarPrecedenceRecognition

@[expose] public section

/-! Finite derivations and source-length fuel for grouped primaries and
nested subscript modes. Each recursive expression starts later in the unit. -/
namespace Silver.ScalarExpression.Precedence

abbrev AtomGrammar (Mode : Type) := (Mode → Nat → Parsed → Prop) → Mode → Nat → Parsed → Prop

def nestedDepth {Mode : Type} (text : Source) (Atom : AtomGrammar Mode) : Nat → Mode → Bool → Nat → Parsed → Prop
  | 0 => fun _ _ _ _ => False
  | depth + 1 => fun mode =>
    let child m := nestedDepth text Atom depth m true
    ExpressionAt text (PrimaryAt text (Atom child mode) (child mode))

theorem nestedDepth_bounds {Mode : Type} {text : Source} {Atom : AtomGrammar Mode}
    (leaf : ∀ Child, (∀ mode, SourceBounds text (Child mode)) → ∀ mode, SourceBounds text (Atom Child mode))
    (depth : Nat) : ∀ mode sign, SourceBounds text (nestedDepth text Atom depth mode sign) := by
  induction depth with
  | zero => intro _ _ _ _ _ source; cases source
  | succ depth ih =>
    intro mode sign
    exact ExpressionAt.bounds (PrimaryAt.bounds (leaf _ (fun m => ih m true) mode) (ih mode true)) sign

theorem readNested_depth {Mode : Type} {text : Source} {Atom : AtomGrammar Mode} {readAtom : AtomReader Mode}
    (leaf : ∀ fuel recurse Child, (∀ m, ReaderSound text (recurse m) (Child m)) →
      ∀ mode, ReaderSound text (readAtom fuel recurse mode) (Atom Child mode))
    (fuel : Nat) : ∀ mode sign, ReaderSound text (readNested text readAtom fuel mode sign)
      (nestedDepth text Atom fuel mode sign) := by
  induction fuel with
  | zero => intro _ _ _ _ _ reading; cases reading
  | succ fuel ih =>
    intro mode sign
    exact readExpression_sound (readPrimary_sound (leaf _ _ _ (fun m => ih m true) mode) (ih mode true)) sign

theorem readNested_bounds {Mode : Type} {text : Source} {readAtom : AtomReader Mode}
    (leaf : ∀ fuel (recurse : Mode → Nat → Option Parsed),
      (∀ m, SourceBounds text (fun p v => recurse m p = some v)) →
      ∀ mode, SourceBounds text (fun p v => readAtom fuel recurse mode p = some v))
    (fuel : Nat) : ∀ mode sign, SourceBounds text (fun p v => readNested text readAtom fuel mode sign p = some v) := by
  induction fuel with
  | zero => intro _ _ _ _ _ reading; cases reading
  | succ fuel ih =>
    intro mode sign
    exact readExpression_bounds (readPrimary_bounds (leaf _ _ (fun m => ih m true) mode) (ih mode true)) sign

theorem nestedDepth_complete {Mode : Type} {text : Source} {Atom : AtomGrammar Mode} {readAtom : AtomReader Mode}
    (leafBounds : ∀ Child, (∀ mode, SourceBounds text (Child mode)) → ∀ mode, SourceBounds text (Atom Child mode))
    (leafComplete : ∀ fuel lower recurse Child, text.length + 1 - lower < fuel + 1 →
      (∀ m, ReaderComplete text (lower + 1) (recurse m) (Child m)) →
      ∀ mode, ReaderComplete text lower (readAtom fuel recurse mode) (Atom Child mode))
    {mode sign position value depth} (reading : nestedDepth text Atom depth mode sign position value)
    (fuel : Nat) (bounded : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    readNested text readAtom fuel mode sign position = some value := by
  induction fuel generalizing depth mode sign position value with
  | zero => omega
  | succ fuel ih =>
    cases depth with
    | zero => cases reading
    | succ depth =>
      have children : ∀ m, ReaderComplete text (position + 1) (readNested text readAtom fuel m true)
          (nestedDepth text Atom depth m true) := by
        intro m p v later bound child
        exact ih child bound (by omega)
      have childBounds := fun m => nestedDepth_bounds leafBounds depth m true
      exact ExpressionAt.complete
        (PrimaryAt.complete (leafComplete _ position _ _ enough children mode) (children mode))
        (PrimaryAt.bounds (leafBounds _ childBounds mode) (childBounds mode))
        sign position value (Nat.le_refl _) bounded reading

theorem nestedDepth_start {Mode : Type} {text : Source} {Atom : AtomGrammar Mode}
    {depth mode sign position value} (found : nestedDepth text Atom depth mode sign position value) :
    0 < position := by
  cases depth with
  | zero => cases found
  | succ depth =>
    have nonzero := (ExpressionAt.start found).1
    have positive : position ≠ 0 := by intro zero; simp [skip, zero] at nonzero
    omega

end Silver.ScalarExpression.Precedence
