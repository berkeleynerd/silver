module

public import Silver.ScalarCallMixedBooleanExecution
public import Silver.ScalarCallValidityObservations
public import Silver.ScalarCallDirectCallees
public import Silver.ScalarExpressionFullResult

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence

/-- The two independent effects a declaration installs in its parser state. -/
structure DeclarationEffects where
  queriesValidity : Bool
  directCallees : PackageBindings.RoutineSet
  deriving DecidableEq, Repr

def DeclarationEffects.ofReads (reads : ScalarReadEffects.ReadEffect) : DeclarationEffects :=
  ⟨reads.queriesValidity, reads.directCallees⟩

def DeclarationEffects.ofSource (term : ExpressionActual) (entries : List (Entry ExpressionActual)) : DeclarationEffects :=
  ⟨ReadEffects.queries term entries, ReadEffects.directCallees term entries⟩

theorem DeclarationEffects.complete (ctx : ReadEffects.Context) (term : ExpressionActual)
    (entries : List (Entry ExpressionActual)) :
    ofReads (ReadEffects.complete ctx term entries) = ofSource term entries := by
  unfold ofReads ofSource
  rw [ReadEffects.complete_queries, ReadEffects.complete_callees]

def noDeclarationEffects : DeclarationEffects := DeclarationEffects.ofReads ScalarReadEffects.noReads

namespace NativeInteger

/-- The fields of Integer_Initializer used by scalar declarations and array
components. The query flag includes observations made by nested actuals. -/
structure Operand where
  after : Nat
  bounds : Integer.Interval
  isStatic : Bool
  effects : DeclarationEffects

def Operand.ofResult (value : ScalarExpression.Native.FullResult) : Operand :=
  ⟨value.after, value.bounds, value.isStatic, DeclarationEffects.ofReads value.reads⟩

def Operand.fromSource (caller : Caller) : Option Mixed.CheckedInteger → Operand
  | none => ⟨0, .empty, false, noDeclarationEffects⟩
  | some value =>
      ⟨value.original.after, value.bounds, value.original.value.term.isStatic caller.analysis.static,
        DeclarationEffects.ofSource (.integer value.original.value.term) value.original.value.entries⟩

end NativeInteger

namespace NativeBoolean

def cursor : Option Mixed.CheckedBoolean → Nat
  | none => 0
  | some value => value.original.after

def effects : Option Mixed.CheckedBoolean → DeclarationEffects
  | none => noDeclarationEffects
  | some value => DeclarationEffects.ofSource (.boolean value.original.value.term) value.original.value.entries

def queries (value : Option Mixed.CheckedBoolean) : Bool := (effects value).queriesValidity

/-- The cursor and both effects come from one physical condition call. -/
def observed (value : Predicate.ConditionResult × ScalarReadEffects.ReadEffect) : Nat × DeclarationEffects :=
  (value.1.after, DeclarationEffects.ofReads value.2)

end NativeBoolean
end Silver.ScalarFunctions.Initializers
