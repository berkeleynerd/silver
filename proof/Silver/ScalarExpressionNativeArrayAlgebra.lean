module

public import Silver.ScalarExpressionNativeAlgebra

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option linter.unusedSimpArgs false

variable (arrays : ArrayBindings.Metadata) (initials : ArrayBindings.Initials) (elaborating : Bool)

theorem literal_arrays_correspondence (names : Environment) (number : ScalarLiteral.Result) (negative : Bool) :
    literalResult number negative = summarizeArrays names arrays initials elaborating (literal number negative) := by
  simpa only [metadata_summary] using literal_result_summary (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) names number negative

theorem unary_arrays_correspondence (names : Environment) (parsed : Option Parsed) (negative : Bool) :
    unaryResult (summarizeArrays names arrays initials elaborating parsed) negative =
      summarizeArrays names arrays initials elaborating (parsed.map fun value => unary value negative) := by
  simpa only [metadata_summary] using sign_result_summary (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) names parsed negative

theorem binary_arrays_correspondence (names : Environment) (left right : Parsed) (operator : Nat)
    (leftPositive : left.after ≠ 0) (rightPositive : right.after ≠ 0) :
    binaryResult (summarizeArrays names arrays initials elaborating (some left)) (summarizeArrays names arrays initials elaborating (some right)) operator =
      summarizeArrays names arrays initials elaborating (binary left right operator) := by
  simpa only [metadata_summary] using binary_result_summary (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) names left right operator leftPositive rightPositive

theorem close_arrays_correspondence (text : Source) (names : Environment) (parsed : Option Parsed) :
    closeResult text (summarizeArrays names arrays initials elaborating parsed) = summarizeArrays names arrays initials elaborating (close text parsed) := by
  cases parsed with
  | none => simp [summarizeArrays, close, close_invalid]
  | some value =>
      by_cases zero : value.after = 0
      · simp [summarizeArrays, zero, close, symbol, skip, close_invalid]
      · by_cases many : maxOperands < leaves value.expression
        · simp only [summarizeArrays, many, or_true, ↓reduceIte, close_invalid]
          change invalid = summarizeArrays names arrays initials elaborating (if symbol text value.after 41 = 0 then none
            else some {value with after := symbol text value.after 41})
          split <;> simp [summarizeArrays, many]
        · cases inferred : value.expression.infer (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) with
          | none =>
              simp only [summarizeArrays, zero, many, or_self, ↓reduceIte, inferred, close_invalid]
              change invalid = summarizeArrays names arrays initials elaborating (if symbol text value.after 41 = 0 then none
                else some {value with after := symbol text value.after 41})
              split <;> simp [summarizeArrays, many, inferred]
          | some bounds =>
              simp only [summarizeArrays, zero, many, or_self, ↓reduceIte, inferred, closeResult,
                close, Option.bind_some]
              split <;> simp [summarizeArrays, many, inferred, *]

theorem summarizeArrays_after_update (names : Environment) (value : Parsed) (finish : Nat)
    (positive : value.after ≠ 0) (finishPositive : finish ≠ 0)
    (success : (summarizeArrays names arrays initials elaborating (some value)).after ≠ 0) :
    summarizeArrays names arrays initials elaborating (some {value with after := finish}) =
      {summarizeArrays names arrays initials elaborating (some value) with after := finish} := by
  simp only [summarizeArrays, positive, finishPositive, false_or]
  split
  · simp [summarizeArrays, positive, * , invalid] at success
  · cases found : value.expression.infer (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) with
    | none => simp [summarizeArrays, found, * , invalid] at success
    | some bounds => rfl

theorem parenthesized_arrays_correspondence (names : Environment) (value : Parsed) (finish : Nat)
    (positive : value.after ≠ 0) (finishPositive : finish ≠ 0) :
    summarizeArrays names arrays initials elaborating (some ⟨finish, .parenthesized value.expression⟩) =
      if (summarizeArrays names arrays initials elaborating (some value)).after = 0 then invalid
      else {summarizeArrays names arrays initials elaborating (some value) with after := finish} := by
  simp only [summarizeArrays, positive, finishPositive, leaves, Integer.Expr.infer,
    isStatic, false_or]
  split
  · rfl
  · cases found : value.expression.infer (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) with
    | none => rfl
    | some bounds => simp [positive]

theorem summarizeArrays_zero {names : Environment} {parsed : Option Parsed}
    (zero : (summarizeArrays names arrays initials elaborating parsed).after = 0) : summarizeArrays names arrays initials elaborating parsed = invalid := by
  cases parsed with
  | none => rfl
  | some value =>
      simp only [summarizeArrays] at zero ⊢
      split
      · rfl
      · rename_i good
        cases found : value.expression.infer (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) with
        | none => rfl
        | some bounds => simp only [ite_eq_right good, found] at zero; omega

end Silver.ScalarExpression.Native
