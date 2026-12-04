module

public import Silver.ScalarExpressionNativeAlgebra
public import Silver.ScalarOutputIntegerGroups

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option linter.unusedSimpArgs false

theorem close_correspondence (text : Source) (names : Environment) (parsed : Option Parsed) :
    closeResult text (summarize names parsed) = summarize names (close text parsed) := by
  cases parsed with
  | none => simp [summarize, close, close_invalid]
  | some value =>
      by_cases zero : value.after = 0
      · simp [summarize, zero, close, symbol, skip, close_invalid]
      · by_cases many : maxOperands < leaves value.expression
        · simp only [summarize, many, or_true, ↓reduceIte, close_invalid]
          change invalid = summarize names (if symbol text value.after 41 = 0 then none
            else some {value with after := symbol text value.after 41})
          split <;> simp [summarize, many]
        · cases inferred : value.expression.infer (ranges names) with
          | none =>
              simp only [summarize, zero, many, or_self, ↓reduceIte, inferred, close_invalid]
              change invalid = summarize names (if symbol text value.after 41 = 0 then none
                else some {value with after := symbol text value.after 41})
              split <;> simp [summarize, many, inferred]
          | some bounds =>
              simp only [summarize, zero, many, or_self, ↓reduceIte, inferred, closeResult,
                close, Option.bind_some]
              split <;> simp [summarize, many, inferred, *]

theorem summarize_after_update (names : Environment) (value : Parsed) (finish : Nat)
    (positive : value.after ≠ 0) (finishPositive : finish ≠ 0)
    (success : (summarize names (some value)).after ≠ 0) :
    summarize names (some {value with after := finish}) =
      {summarize names (some value) with after := finish} := by
  simp only [summarize, positive, finishPositive, false_or]
  split
  · simp [summarize, positive, * , invalid] at success
  · cases found : value.expression.infer (ranges names) with
    | none => simp [summarize, found, * , invalid] at success
    | some bounds => rfl

theorem parenthesized_correspondence (names : Environment) (value : Parsed) (finish : Nat)
    (positive : value.after ≠ 0) (finishPositive : finish ≠ 0) :
    summarize names (some ⟨finish, .parenthesized value.expression⟩) =
      if (summarize names (some value)).after = 0 then invalid
      else {summarize names (some value) with after := finish} := by
  simp only [summarize, positive, finishPositive, leaves, Integer.Expr.infer,
    isStatic, false_or]
  split
  · rfl
  · cases found : value.expression.infer (ranges names) with
    | none => rfl
    | some bounds => simp [positive]

theorem summarize_zero {names : Environment} {parsed : Option Parsed}
    (zero : (summarize names parsed).after = 0) : summarize names parsed = invalid := by
  cases parsed with
  | none => rfl
  | some value =>
      simp only [summarize] at zero ⊢
      split
      · rfl
      · rename_i good
        cases found : value.expression.infer (ranges names) with
        | none => rfl
        | some bounds => simp only [ite_eq_right good, found] at zero; omega

theorem checkedExpression_congr {text left right} (same : OutputReader.Agree text left right)
    {p : Nat} (bounded : p ≤ text.length + 1) (sign : Bool) :
    checkedExpression text left p sign = checkedExpression text right p sign := by
  unfold checkedExpression
  dsimp only
  rw [OutputReader.signed_congr same sign bounded]
  split
  · rfl
  · exact checkedTail_right_congr (OutputReader.term_congr same) _ _

theorem checkedNestedStep_congr {text atom otherAtom child otherChild}
    (atoms : OutputReader.Agree text atom otherAtom)
    (children : OutputReader.Agree text child otherChild)
    {p : Nat} (bounded : p ≤ text.length + 1) (sign : Bool) :
    checkedNestedStep text atom child p sign = checkedNestedStep text otherAtom otherChild p sign := by
  apply checkedExpression_congr _ bounded sign
  intro q within
  dsimp only
  split
  · exact atoms q within
  · rename_i opened
    rw [children _ (symbol_bounds within opened).2]

theorem checkedNestedStep_summary {text : Source} (names : Environment) (rangesAt : Integer.Ranges)
    {atom child : Nat → Result} {atomSyntax childSyntax : Nat → Option Parsed}
    (atomSpan : Precedence.SourceBounds text (fun q v => atomSyntax q = some v))
    (childSpan : Precedence.SourceBounds text (fun q v => childSyntax q = some v))
    (atoms : OutputReader.Agree text atom (fun q => summarizeIn names rangesAt (atomSyntax q)))
    (children : OutputReader.Agree text child (fun q => summarizeIn names rangesAt (childSyntax q)))
    {p : Nat} (bounded : p ≤ text.length + 1) (sign : Bool) :
    checkedNestedStep text atom child p sign =
      summarizeIn names rangesAt (Precedence.readExpression text (Precedence.readPrimary text atomSyntax childSyntax) p sign) := by
  rw [← checked_expression_summary names rangesAt (Precedence.readPrimary_bounds atomSpan childSpan) p bounded sign]
  apply checkedExpression_congr _ bounded sign
  intro q within
  unfold Precedence.readPrimary
  dsimp only
  split
  · exact atoms q within
  · rename_i opened
    rw [children _ (symbol_bounds within opened).2]
    exact close_group_summary rangesAt text names _

theorem readFuel_correspondence {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) (fuel position maskFirst maskAfter : Nat)
    (allowSign : Bool) (bound : position ≤ text.length + 1) :
    readFuel fuel text position names maskFirst maskAfter allowSign =
      summarize names (parseFuel fuel text position names maskFirst maskAfter allowSign) := by
  induction fuel generalizing position allowSign with
  | zero => rfl
  | succ fuel ih =>
      rw [scalar_summary]
      simp only [readFuel, readStep, parseFuel, Precedence.readNested]
      apply checkedNestedStep_summary names (ranges names)
        (atom := fun q => atomResult text q names maskFirst maskAfter false)
        (child := fun q => readFuel fuel text q names maskFirst maskAfter true)
        (atomSyntax := fun q => atom text q names maskFirst maskAfter false)
        (childSyntax := fun q => parseFuel fuel text q names maskFirst maskAfter true)
        (fun _ _ b h => atom_bounds b h) (fun _ _ b h => parseFuel_bounds b h) _ _ bound allowSign
      · intro q _
        simpa only [← scalar_summary] using atom_correspondence valid q maskFirst maskAfter false
      · intro q b
        simpa only [← scalar_summary] using ih q true b

theorem parseFuel_zero (fuel : Nat) (text : Source) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) :
    parseFuel fuel text 0 names maskFirst maskAfter allowSign = none := by
  simp [parseFuel]

theorem readFuel_eq_read {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) (fuel position maskFirst maskAfter : Nat)
    (allowSign : Bool) (bound : position ≤ text.length + 1)
    (enough : text.length + 1 - position < fuel) :
    readFuel fuel text position names maskFirst maskAfter allowSign =
      read text position names maskFirst maskAfter allowSign := by
  rw [readFuel_correspondence valid fuel position maskFirst maskAfter allowSign bound]
  unfold read
  by_cases zero : position = 0
  · subst position; simp [parseFuel_zero]
  · congr 1
    cases found : parseFuel fuel text position names maskFirst maskAfter allowSign with
    | none =>
        cases other : parseFuel (text.length + 1) text position names maskFirst maskAfter allowSign with
        | none => rfl
        | some value =>
            have complete := parseFuel_complete (parseFuel_sound bound other) fuel bound enough
            rw [found] at complete
            cases complete
    | some value =>
        exact (parseFuel_complete (parseFuel_sound bound found) (text.length + 1) bound (by omega)).symm

theorem readFuel_large {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) (fuel position maskFirst maskAfter : Nat)
    (allowSign : Bool) (bound : position ≤ text.length + 1) (large : text.length < fuel) :
    readFuel fuel text position names maskFirst maskAfter allowSign =
      read text position names maskFirst maskAfter allowSign := by
  by_cases zero : position = 0
  · subst position
    rw [readFuel_correspondence valid fuel 0 maskFirst maskAfter allowSign (by omega)]
    simp [read, parseFuel_zero]
  · exact readFuel_eq_read valid fuel position maskFirst maskAfter allowSign bound (by omega)

theorem read_step {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) (position maskFirst maskAfter : Nat)
    (allowSign : Bool) (bound : position ≤ text.length + 1) :
    readStep scalarReader text position names maskFirst maskAfter allowSign =
      read text position names maskFirst maskAfter allowSign := by
  have equation := readFuel_large valid (text.length + 2) position maskFirst maskAfter allowSign bound (by omega)
  rw [show text.length + 2 = (text.length + 1) + 1 from rfl, readFuel] at equation
  have same : readStep (readFuel (text.length + 1)) text position names maskFirst maskAfter allowSign =
      readStep scalarReader text position names maskFirst maskAfter allowSign := by
    apply checkedNestedStep_congr (fun _ _ => rfl) _ bound allowSign
    intro q within
    exact readFuel_large valid _ q maskFirst maskAfter true within (by omega)
  exact same.symm.trans equation

end Silver.ScalarExpression.Native
