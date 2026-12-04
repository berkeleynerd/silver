module

public import Silver.ScalarPrecedenceResults
public import Silver.ScalarReadEffects

@[expose] public section

namespace Silver.ScalarExpression.Native
open ScalarReadEffects

/-- The native record includes effects; the existing four-field result is its
value/admission projection. Effects are preserved separately, never erased from
the source representation or from writable-alias checking. -/
structure FullResult extends Result where
  reads : ReadEffect
  deriving DecidableEq, Repr

def fullInvalid : FullResult := ⟨invalid, noReads⟩

def fullLiteralResult (number : ScalarLiteral.Result) (negative : Bool) : FullResult :=
  ⟨literalResult number negative, noReads⟩

def fullUnaryResult (operand : FullResult) (operator : Nat) : FullResult :=
  let value := unaryOperatorResult operand.toResult operator
  ⟨value, if value.after = 0 then noReads else operand.reads⟩

def fullBinaryResult (left right : FullResult) (operator : Nat) : FullResult :=
  let value := binaryResult left.toResult right.toResult operator
  ⟨value, if value.after = 0 then noReads else unionReads left.reads right.reads⟩

def fullCloseResult (text : Source) (value : FullResult) : FullResult :=
  let result := closeResult text value.toResult
  ⟨result, if result.after = 0 then noReads else value.reads⟩

@[simp] theorem fullLiteral_projection (number : ScalarLiteral.Result) (negative : Bool) :
    (fullLiteralResult number negative).toResult = literalResult number negative := rfl
@[simp] theorem fullUnary_projection (operand : FullResult) (operator : Nat) :
    (fullUnaryResult operand operator).toResult = unaryOperatorResult operand.toResult operator := rfl
@[simp] theorem fullBinary_projection (left right : FullResult) (operator : Nat) :
    (fullBinaryResult left right operator).toResult = binaryResult left.toResult right.toResult operator := rfl
@[simp] theorem fullClose_projection (text : Source) (value : FullResult) :
    (fullCloseResult text value).toResult = closeResult text value.toResult := rfl

def FullResult.Typed (value : FullResult) : Prop :=
  ResultType value.toResult ∧ value.reads.stateReads.length = PackageBindings.maxStates

end Silver.ScalarExpression.Native
