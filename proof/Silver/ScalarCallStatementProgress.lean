module

public import Silver.ScalarCallLoopExecution
public import Silver.ScalarCallMixedStatements

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Statements
open Predicate Packages Loops

theorem Runtime.write_progress {state : Runtime} {layout : FrameLayout} {analysis : Integer.Analysis}
    {booleans : Boolean.Analysis} {target : Target} {domain : ScalarType} (value : ScalarFunctions.Value)
    (unique : layout.Injective) (checked : target.check analysis booleans domain = true) :
    Progress analysis layout state (state.write layout target value) := by
  refine Progress.ofAppend rfl rfl ⟨[], (List.append_nil _).symm⟩ ?_
  intro index fixed
  change ((state.shared.write (layout.place (ScalarProcedures.targetCell target)) value).view layout).integers index = _
  rw [state.shared.view_write_total unique (ScalarProcedures.targetCell target) value]
  have same := ScalarProcedures.target_integer_unchanged
    (state := scalarState (state.shared.view layout)) (value := value) checked fixed
  rw [← scalarState_write] at same
  exact same

theorem Runtime.emit_progress (state : Runtime) (layout : FrameLayout)
    (analysis : Integer.Analysis) (effect : Sequence.Effect) :
    Progress analysis layout state (state.emit effect) :=
  Progress.ofAppend rfl rfl ⟨[effect], rfl⟩ (fun _ _ => rfl)

private theorem array_target {p : ArrayWrite.Payload} {caller : Caller} {flow : Flow}
    {bodies : Bodies} {state : State} {target : Target} {value : ScalarFunctions.Value}
    (storage : p.storageReady caller flow = true) (nonempty : p.item.componentBounds.isEmpty = false)
    (read : p.evaluate caller bodies state = some (target, value)) :
    target.check caller.analysis caller.booleans p.domain = true := by
  unfold ArrayWrite.Payload.evaluate at read
  obtain ⟨indexValue, _, remaining⟩ := Option.bind_eq_some_iff.mp read
  cases indexValue with
  | boolean _ | array _ => contradiction
  | integer index =>
    dsimp only at remaining
    split at remaining
    · rename_i inside
      obtain ⟨v, _, done⟩ := Option.bind_eq_some_iff.mp remaining
      cases done
      exact (p.targetChecked storage inside nonempty).1
    · contradiction

/-- Source-selected writes cannot modify an enclosing loop index. The proof
uses the actual target check and preserves the complete input/effect state. -/
theorem StepAt.progress {file ctx catalog static lengths before item after}
    (source : StepAt file ctx catalog static lengths before item after)
    (readers : ReaderFacts file ctx catalog static lengths)
    {env : Environment} {layout : FrameLayout} {state result : Runtime}
    (unique : layout.Injective) (ran : item.run ctx env layout state = some result) :
    Progress ctx.analysis layout state result := by
  obtain ⟨checks, checked, _⟩ := source.checked readers
  cases source with
  | null => cases ran; exact Progress.refl _ _ _
  | reject => cases ran; exact Runtime.emit_progress _ _ _ _
  | @assignment rhs present selected original start bounded compatible within accepted progress =>
    simp only [Statement.check] at checked
    split at checked
    · rename_i guards
      have targetOK := (Bool.and_eq_true_iff.mp guards).2
      obtain ⟨value, _, next⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp next
      cases done
      exact Runtime.write_progress value unique targetOK
    · contradiction
  | @arrayAssignment r present selected original arrays advanced progress =>
    obtain ⟨_, _, _, accepted, _⟩ := original.checked readers.readers arrays readers.body
    have storage := r.payload.sourceStorage (facts := before.scan.facts) arrays original.member original.mutable readers.body
    obtain ⟨pair, evaluated, tail⟩ := Option.bind_eq_some_iff.mp ran
    rcases pair with ⟨target, value⟩
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    exact Runtime.write_progress value unique (array_target storage.1 storage.2 evaluated)
  | textAssignment =>
    obtain ⟨_, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    exact Progress.ofAppend rfl rfl ⟨[], (List.append_nil _).symm⟩ (fun _ _ => rfl)
  | output original names compatible within =>
    obtain ⟨effect, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    exact Runtime.emit_progress _ _ _ _

theorem SourceAt.progress {file ctx catalog static lengths before block after}
    (source : SourceAt file ctx catalog static lengths before block after)
    (readers : ReaderFacts file ctx catalog static lengths)
    {env : Environment} {layout : FrameLayout} {state result : Runtime}
    (unique : layout.Injective) (ran : Block.run ctx env layout state block = some result) :
    Progress ctx.analysis layout state result := by
  induction source generalizing state with
  | nil => cases ran; exact Progress.refl _ _ _
  | cons head tail ih =>
    obtain ⟨next, first, remaining⟩ := Option.bind_eq_some_iff.mp ran
    exact (head.progress readers unique first).trans (ih remaining)

end Silver.ScalarFunctions.Occurrence.Mixed.Statements
