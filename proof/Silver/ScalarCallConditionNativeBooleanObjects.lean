module

public import Silver.ScalarCallConditionNativeBooleanLeaf
public import Silver.ScalarOutputBindingQualifier

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate PackageBindings ScalarReadEffects ScalarExpression.Native.OutputReader

/-- The source occurrence and its selected declaration agree on qualification.
That identity determines both the package state bit and the watched-object bit. -/
private theorem named_binding (frame : Frame) (ref : QualifiedNames.Reference) {i : Nat}
    (selected : BooleanBindings.lookup frame.text frame.context.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = i)
    (found : i ≠ 0) :
    let origin : ReadEffects.Context := ⟨frame.context, frame.catalog, frame.policy.watch⟩
    booleanBinding frame ref = ⟨ref.after, ReadEffects.booleanRead origin i⟩ ∧ (ReadEffects.booleanRead origin i).Canonical := by
  have bound := BooleanBindings.lookup_bound frame.text frame.context.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  rw [selected] at bound
  have qualification := AtomSource.boolean_qualification frame.text frame.context.booleanNames ref i selected found
  simp only [booleanBinding, selected, found, ↓reduceIte, ReadEffects.booleanRead, Nat.pos_of_ne_zero found, bound,
    and_self, qualification, true_and]
  exact ReadEffects.bindingRead_canonical ..

private theorem object_fields (frame : Frame) (model : ActiveFlow → Flow) (bodies : Bodies) (facts : ActiveFlow)
    {p after : Nat} {cond : Condition} (source : BooleanAtomAt frame.text frame.context p cond after) :
    let origin : ReadEffects.Context := ⟨frame.context, frame.catalog, frame.policy.watch⟩
    let parsed := inheritedCondition after cond
    booleanBinding frame (QualifiedNames.read frame.text p) = leafProjection origin (some ⟨parsed, facts, facts⟩) ∧
      opaqueOutcomes frame.context model bodies facts parsed = some (facts, facts) := by
  cases source with
  | @name ref original found =>
    have named := named_binding frame ref rfl found
    have initialized : (callerAt frame.context).booleans.initialized _ = true :=
      Bool.or_eq_true_iff.mpr (Or.inr (BooleanBindings.lookup_initialized found))
    rw [QualifiedNames.read_complete original]
    constructor
    · rw [named.1]
      exact congrArg (fun e => (⟨ref.after, e⟩ : NativeInput.Result)) (unionReads_empty_right _ named.2).symm
    · simp [opaqueOutcomes, inheritedCondition, BooleanOperand.analyze, Condition.checkBounds, initialized]
  | @literal value ref original _ missing _ =>
    rw [QualifiedNames.read_complete original]
    constructor
    · simp only [booleanBinding, missing, ↓reduceIte]
      exact congrArg (fun e => (⟨ref.after, e⟩ : NativeInput.Result)) (unionReads_empty_right _ noReads_canonical).symm
    · rfl

/-- Once the source chooses an ordinary Boolean, its full read result agrees
with the original literal or declaration reading at the same incoming flow. -/
theorem boolean_object_projection (frame : Frame) (model : ActiveFlow → Flow) (bodies : Bodies)
    (facts : ActiveFlow) (p : Nat) (present : booleanAtomAfter frame.text frame.context p ≠ 0) :
    booleanBinding frame (QualifiedNames.read frame.text p) =
      leafProjection ⟨frame.context, frame.catalog, frame.policy.watch⟩
        ((checkedRelations (fun _ => ordinaryFlags frame.text frame.context) (opaqueOutcomes frame.context model bodies)).read facts p) := by
  let cond := (booleanAtom_sound present).1.choose
  let parsed := inheritedCondition (booleanAtomAfter frame.text frame.context p) cond
  have fields := object_fields frame model bodies facts (booleanAtom_sound present).1.choose_spec
  have picked : (ordinaryFlags frame.text frame.context).read p = some parsed := dite_eq_left present
  have full : (checkedRelations (fun _ => ordinaryFlags frame.text frame.context)
      (opaqueOutcomes frame.context model bodies)).read facts p = some ⟨parsed, facts, facts⟩ :=
    Option.bind_eq_some_iff.mpr ⟨parsed, picked, Option.bind_eq_some_iff.mpr ⟨_, fields.2, rfl⟩⟩
  rw [full]
  exact fields.1

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
