module

public import Silver.FunctionDeclarationTypeSpan
public import Silver.ScalarReferenceNative

@[expose] public section

/-! Additional Static postconditions of the native type/reference readers.
The existing runtime contracts and interpretation domains are unchanged. These
facts hold for every bounded cursor, including zero and rejected inputs; the
success premises below are the implications in the native postconditions. -/

namespace Silver.NativeTypeSpanContracts
open Compose Compose.Expressions

theorem readReference_static (text : Source) (position : Nat)
    (bound : position ≤ text.length + 1)
    (accepted : (QualifiedNames.read text position).after ≠ 0) :
    0 < position ∧ Cursor.triviaPosition text position < (QualifiedNames.read text position).after := by
  have positive : 0 < position := by
    apply Nat.pos_of_ne_zero
    intro zero
    subst position
    exact accepted rfl
  have skippedBound : QualifiedNames.skip text position ≤ text.length + 1 :=
    model_skip_valid text position bound
  have skipped := QualifiedNames.read_success text (QualifiedNames.skip text position)
    skippedBound (by rwa [QualifiedNames.read_skipped])
  have consumed : QualifiedNames.skip text position < (QualifiedNames.read text position).after := by
    simpa only [QualifiedNames.read_skipped] using skipped.2.2.1
  exact ⟨positive, by simpa only [QualifiedNames.skip, Nat.ne_of_gt positive, ite_false] using consumed⟩

theorem readReference_interpreted_static (calls : ScalarExpression.Native.Calls)
    (text : Source) (position : Nat) (bound : position ≤ text.length + 1)
    (skipMeaning : ∀ next, next ≤ text.length + 1 →
      calls.skip text next = ScalarExpression.skip text next)
    (nameMeaning : ∀ next, next ≤ text.length + 1 →
      calls.nameAfter text next = ScalarExpression.nameAfter text next)
    (equation : calls.readReference text position = ScalarExpression.Native.referenceBody.eval calls
      ({text, position} : ScalarExpression.Native.Context).locals)
    (accepted : (calls.readReference text position).after ≠ 0) :
    0 < position ∧ Cursor.triviaPosition text position < (calls.readReference text position).after := by
  rw [equation, ScalarExpression.Native.reference_body_meaning calls text position bound
    skipMeaning nameMeaning] at accepted ⊢
  exact readReference_static text position bound accepted

theorem scalarTypeAt_static (text : Source) (state : ParserState) (position : Nat)
    (bound : position ≤ text.length + 1)
    (accepted : (scalarTypeAt text state position).after ≠ 0) :
    0 < position ∧ skipAt text position < (scalarTypeAt text state position).after := by
  have afterEq := (scalarTypeAt_after text state position).resolve_left accepted
  have referenceAccepted : (QualifiedNames.read text position).after ≠ 0 :=
    fun zero => accepted (afterEq.trans zero)
  have span := readReference_static text position bound referenceAccepted
  refine ⟨span.1, ?_⟩
  rw [afterEq]
  simpa only [skipAt, Nat.ne_of_gt span.1, ite_false] using span.2

theorem arrayTypeAt_static (text : Source) (state : ParserState) (position : Nat)
    (accepted : arrayTypeAt text state position ≠ 0) : 0 < position := by
  apply Nat.pos_of_ne_zero
  intro zero
  subst position
  exact accepted (by simp [arrayTypeAt, skipAt])

theorem functionTypeAt_static (text : Source) (state : ParserState) (position : Nat)
    (bound : position ≤ text.length + 1)
    (accepted : (functionTypeAt text state position).after ≠ 0) :
    skipAt text position < (functionTypeAt text state position).after :=
  ((functionTypeAt_span text state position bound).resolve_left accepted).2.1

theorem formalTypeAt_static (text : Source) (state : ParserState) (position : Nat)
    (bound : position ≤ text.length + 1)
    (accepted : (formalTypeAt text state position).after ≠ 0) :
    skipAt text position < (formalTypeAt text state position).after :=
  ((formalTypeAt_span text state position bound).resolve_left accepted).2.1

end Silver.NativeTypeSpanContracts
