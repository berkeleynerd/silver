module

public import Silver.ScalarArrayAttributeEquations
public import Silver.ScalarExpressionNativeTableStep

@[expose] public section

namespace Silver.ScalarExpression.Native

theorem interpreted_arrayAtom (calls : Calls) (primitives : Primitives calls) (equations : ProjectionEquations calls)
    (text : Source) (valid : ValidText text) (position : Nat) (names : Environment) (maskFirst maskAfter target : Nat)
    (arrays : ArrayBindings.Table) (initials : ArrayBindings.Initials) (elaborating : Bool)
    (bound : position ≤ text.length + 1) (environment : ValidEnvironment text names)
    (mask : ValidMask text maskFirst maskAfter) (metadata : ArrayBindings.ValidTable text arrays)
    (values : ArrayBindings.ValidInitials initials) (targetPositive : 0 < target) (targetBound : target ≤ arrays.items.length)
    (recurse : ∀ next sign, position < next → next ≤ text.length + 1 →
      calls.readExpression text next names maskFirst maskAfter sign arrays [] false .noElements = tableReader text next names maskFirst maskAfter sign arrays [] false .noElements) :
    calls.readArrayAtom text position names maskFirst maskAfter target arrays initials elaborating =
      tableArrayAtomStep (@tableReader) text position names maskFirst maskAfter target arrays initials elaborating := by
  rw [equations.arrayAtom text valid position names maskFirst maskAfter target arrays initials elaborating
      bound environment mask metadata values targetPositive targetBound, arrayAtom_denotation]
  unfold arrayAtomEquation tableArrayAtomStep
  rw [interpreted_symbol calls primitives equations text valid position 40 bound (by decide)]
  dsimp only
  split
  · rfl
  · rename_i opened
    have opening := symbol_bounds bound (show symbol text position 40 ≠ 0 by omega)
    rw [recurse _ true opening.1 opening.2]
    have childType : ResultType (tableReader text (symbol text position 40) names maskFirst maskAfter true arrays [] false .noElements) :=
      table_read_type valid opening.2
    have childBound : (tableReader text (symbol text position 40) names maskFirst maskAfter true arrays [] false .noElements).after ≤ text.length + 1 := by
      by_cases zero : (tableReader text (symbol text position 40) names maskFirst maskAfter true arrays [] false .noElements).after = 0
      · omega
      · exact (table_read_bounds opening.2 zero).2.1
    rw [interpreted_symbol calls primitives equations text valid _ 41 childBound (by decide)]
    have itemValid := (metadata.binding_valid targetPositive targetBound).2.1
    have itemType := ArrayBindings.validNativeBinding_type itemValid
    rw [ArrayBindings.Native.interpreted_contains calls.arrays primitives.arrayPrimitives primitives.arrayEquations
      _ _ itemType childType.2.1]
    split
    · rfl
    · rename_i accepted
      have inside : ArrayBindings.contains (ArrayBindings.binding arrays.items target)
          (tableReader text (symbol text position 40) names maskFirst maskAfter true arrays [] false .noElements).bounds = true := by
        cases found : ArrayBindings.contains (ArrayBindings.binding arrays.items target)
          (tableReader text (symbol text position 40) names maskFirst maskAfter true arrays [] false .noElements).bounds <;> simp_all
      rw [ArrayBindings.Native.interpreted_readSingletonBounds calls.arrays primitives.arrayPrimitives primitives.arrayEquations
        arrays initials elaborating target _ metadata.2.1 values targetPositive targetBound itemValid inside]

/-- Singleton cells recover the original array projection for any initializer
list. The lower storage helper also accepts independently bounded endpoints. -/
theorem singleton_arrayAtom_model (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter target : Nat) (arrays : ArrayBindings.Table)
    (initials : ArrayBindings.Initials) (elaborating : Bool) :
    modelCalls.readArrayAtom text position names maskFirst maskAfter target arrays initials elaborating =
      arrayAtomBody.eval modelCalls ({text, position, names, maskFirst, maskAfter, target, arrays, initials, elaborating} : Context).locals := by
  rw [arrayAtom_denotation]
  simp only [arrayAtomEquation, modelCalls, ArrayBindings.Native.Calls.readSingletonBounds,
    ArrayBindings.Native.modelCalls, ArrayBindings.Native.singletonStorage, ArrayBindings.InitializerCells.readViewBounds_singletons]
  rfl

end Silver.ScalarExpression.Native
