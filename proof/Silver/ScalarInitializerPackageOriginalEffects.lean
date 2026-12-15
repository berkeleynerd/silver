module

public import Silver.ScalarInitializerPackagePhysicalEffects
public import Silver.ScalarInitializerPackageObjectValues

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Predicate Compose Packages PackageStored

/-- The effect term is exactly the operand returned by the declaration
checker. Equality comes from the shared original parse, not merely equal
cursor or interval fields. -/
theorem checked_integer_effects {text : Source} {g : Grammar text IntegerOperand}
    {caller : Caller} {origin : ReadEffects.Context} {bodies flow position value}
    (checked : checkInteger g caller bodies position flow = some value)
    (positive : (integerResult origin bodies flow (g.read position)).after ≠ 0) :
    (integerResult origin bodies flow (g.read position)).reads =
      ReadEffects.complete origin (.integer value.original.value.term) value.original.value.entries := by
  obtain ⟨parsed, selected, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨bounds, _, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨actual, source, effects⟩ := integer_effects positive
  have same := Option.some.inj (selected.symm.trans source)
  cases same
  exact effects

/-- A checked condition operand retains the complete native branch reading.
This connects the semantic Boolean row to the returned source read mask. -/
theorem checked_boolean_effects {text : Source} {g : ConditionGrammar text}
    {facts : ActiveFlow} {caller : Caller} {origin : ReadEffects.Context} {bodies flow position value}
    (checked : checkBoolean (conditionOperand g facts) caller bodies position flow = some value) :
    (match g.read facts position with
      | none => (invalidCondition facts, ScalarReadEffects.noReads)
      | some reading => (reading.result, ReadEffects.complete origin
          (.boolean reading.original.value.term) reading.original.value.entries)).2 =
      ReadEffects.complete origin (.boolean value.original.value.term) value.original.value.entries := by
  obtain ⟨parsed, selected, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨flows, _, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  change (g.read facts position).map ConditionReading.original = some parsed at selected
  obtain ⟨reading, source, same⟩ := Option.map_eq_some_iff.mp selected
  cases same
  rw [source]

end Silver.ScalarFunctions.Initializers.PackagePhysical

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative

/-- These are the exact records accumulated by the following local-declaration
iteration, including nested-call reads. -/
theorem scalar_reads {calls : Calls} {s out : Frame} (read : scalarStep calls s = some out) :
    out.result.reads = (scalarValue calls s).reads.stateReads := by
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · cases read
    rfl

theorem boolean_reads {calls : Calls} {s out : Frame} (read : booleanStep calls s = some out) :
    out.result.reads = (booleanValue calls s).2 := by
  unfold booleanStep at read
  repeat' first | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)
  all_goals try contradiction
  all_goals cases read; rfl

theorem scalar_callees {calls : Calls} {s out : Frame} (read : scalarStep calls s = some out) :
    out.result.object.frame.directCallees = PackageBindings.unionCallees s.original.directCallees
      (scalarValue calls s).reads.directCallees := by
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · cases read; rfl

theorem boolean_callees {calls : Calls} {s out : Frame} (localObject : s.localObject = true)
    (read : booleanStep calls s = some out) :
    out.result.object.frame.directCallees = PackageBindings.unionCallees s.original.directCallees
      (calls.boolean s.text s.result.object.frame s.result.object.initFirst s.first s.last
        {s.catalog with subtypes := s.result.object.frame.subtypeNames}).2.directCallees := by
  unfold booleanStep at read
  repeat' first | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)
  all_goals try contradiction
  all_goals cases read; simp only [booleanFields, localObject, ↓reduceIte]

theorem finish_reads {calls : Calls} {s : Frame}
    (accepted : (finish calls s).object.frame.position ≠ 0) :
    (finish calls s).reads = s.result.reads := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i live
    rw [ite_eq_right live]

theorem finish_callees {calls : Calls} {s : Frame}
    (accepted : (finish calls s).object.frame.position ≠ 0) :
    (finish calls s).object.frame.directCallees = s.result.object.frame.directCallees := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i live
    rw [ite_eq_right live]

end Silver.ScalarFunctions.Initializers.PackageObjectNative
