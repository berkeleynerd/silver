module

public import Silver.ScalarInitializerPackageObjectRows
public import Silver.ScalarInitializerOriginalRows
public import Silver.ScalarInitializerNativeInteger
public import Silver.ScalarInitializerNativeBoolean

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Occurrence Predicate Compose

attribute [local irreducible] Mixed.checkInteger Mixed.checkBoolean scalarValue booleanValue

/-- The actual Integer branch rejects a failed or out-of-domain initializer.
This recovers the successful mixed reading from the native fields; it does
not require a checked initializer as an extra admission premise. -/
theorem scalar_checked {calls : Calls} {s out : Frame} {caller : Caller}
    {candidate : Option Mixed.CheckedInteger}
    (empty : calls.base.empty = Integer.Interval.isEmpty)
    (included : calls.base.included = Integer.Interval.included)
    (observed : (⟨(scalarValue calls s).after, (scalarValue calls s).bounds,
      (scalarValue calls s).isStatic⟩ : NativeInteger.Operand) = NativeInteger.Operand.fromSource caller candidate)
    (read : scalarStep calls s = some out) :
    ∃ value, candidate = some value ∧
      (scalarValue calls s).after = value.original.after ∧
      (scalarValue calls s).bounds = value.bounds ∧
      (scalarValue calls s).isStatic = value.original.value.term.isStatic caller.analysis.static ∧
      (!value.bounds.isEmpty && value.bounds.included s.constraint.bounds) = true ∧
      out.result.object.initAfter = value.original.after ∧
      out.result.object.initialBounds = value.bounds := by
  have guard : ¬((scalarValue calls s).after = 0 || calls.base.empty (scalarValue calls s).bounds ||
      !calls.base.included (scalarValue calls s).bounds s.constraint.bounds ||
      (!s.localObject && decide ((scalarValue calls s).bounds.lower ≠ (scalarValue calls s).bounds.upper)) ||
      s.result.object.frame.scalarNames.length = ScalarExpression.maxBindings) = true := by
    intro failed
    simp only [scalarStep, failed, ↓reduceIte] at read
    contradiction
  have nonzero : (scalarValue calls s).after ≠ 0 := by
    intro zero
    apply guard
    simp only [zero, decide_true, Bool.true_or]
  cases selected : candidate with
  | none =>
    have zero := congrArg NativeInteger.Operand.after observed
    simp only [selected, NativeInteger.Operand.fromSource] at zero
    exact False.elim (nonzero zero)
  | some value =>
    have after := congrArg NativeInteger.Operand.after observed
    have bounds := congrArg NativeInteger.Operand.bounds observed
    have static := congrArg NativeInteger.Operand.isStatic observed
    simp only [selected, NativeInteger.Operand.fromSource] at after bounds static
    have checks : (scalarValue calls s).bounds.isEmpty = false ∧
        (scalarValue calls s).bounds.included s.constraint.bounds = true := by
      rw [empty, included] at guard
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at guard
      constructor
      · exact Bool.eq_false_iff.mpr (fun bad => guard (.inl (.inl (.inl (.inr bad)))))
      · cases value : (scalarValue calls s).bounds.included s.constraint.bounds with
        | false => exact False.elim (guard (.inl (.inl (.inr value))))
        | true => rfl
    have installed := read
    simp only [scalarStep, guard] at installed
    cases installed
    exact ⟨value, rfl, after, bounds, static,
      by rw [← bounds, checks.1, checks.2]; rfl, after, bounds⟩

/-- The Boolean branch likewise recovers its checked condition by the original
returned cursor, without using the placeholder Boolean_Value as a snapshot. -/
theorem boolean_checked {calls : Calls} {s out : Frame}
    {candidate : Option Mixed.CheckedBoolean}
    (observed : (booleanValue calls s).1 = NativeBoolean.cursor candidate)
    (read : booleanStep calls s = some out) :
    ∃ value, candidate = some value ∧ (booleanValue calls s).1 = value.original.after ∧
      out.result.object.initAfter = value.original.after := by
  have present : (booleanValue calls s).1 ≠ 0 := by
    intro zero
    simp only [booleanStep, zero, decide_true, Bool.true_or, ↓reduceIte] at read
    contradiction
  cases selected : candidate with
  | none =>
    rw [selected] at observed
    exact False.elim (present observed)
  | some value =>
    have after : (booleanValue calls s).1 = value.original.after := by
      simpa only [selected, NativeBoolean.cursor] using observed
    refine ⟨value, rfl, after, ?_⟩
    unfold booleanStep at read
    repeat' first | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)
    all_goals try contradiction
    all_goals cases read; exact after

end Silver.ScalarFunctions.Initializers.PackageObjectNative
