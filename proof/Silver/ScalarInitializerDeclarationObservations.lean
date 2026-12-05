module

public import Silver.ScalarCallMixedBooleanExecution
public import Silver.ScalarCallValidityObservations
public import Silver.ScalarExpressionFullResult

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence

namespace NativeInteger

/-- The fields of Integer_Initializer used by scalar declarations and array
components. The query flag includes observations made by nested actuals. -/
structure Operand where
  after : Nat
  bounds : Integer.Interval
  isStatic : Bool
  queriesValidity : Bool

def Operand.ofResult (value : ScalarExpression.Native.FullResult) : Operand :=
  ⟨value.after, value.bounds, value.isStatic, value.reads.queriesValidity⟩

def Operand.fromSource (caller : Caller) : Option Mixed.CheckedInteger → Operand
  | none => ⟨0, .empty, false, false⟩
  | some value =>
      ⟨value.original.after, value.bounds, value.original.value.term.isStatic caller.analysis.static,
        ReadEffects.queries (.integer value.original.value.term) value.original.value.entries⟩

end NativeInteger

namespace NativeBoolean

def cursor : Option Mixed.CheckedBoolean → Nat
  | none => 0
  | some value => value.original.after

def queries : Option Mixed.CheckedBoolean → Bool
  | none => false
  | some value => ReadEffects.queries (.boolean value.original.value.term) value.original.value.entries

/-- Both fields come from one physical condition call at the written operand. -/
def observed (value : Predicate.ConditionResult × ScalarReadEffects.ReadEffect) : Nat × Bool :=
  (value.1.after, value.2.queriesValidity)

end NativeBoolean
end Silver.ScalarFunctions.Initializers
