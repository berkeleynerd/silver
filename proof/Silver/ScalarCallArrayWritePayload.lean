module

public import Silver.ScalarCallNativeInputMeaning
public import Silver.ScalarCallReadEffectCalls
public import Silver.PackageSharedCallSafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
open Predicate Packages

/-- Both operands retain their own original occurrence table and are evaluated
against the same incoming store, before the selected component is written. -/
structure Payload where
  item : ArrayBindings.Binding
  indices : Integer.Interval
  subscript : ParsedInput ReadExpression
  value : ParsedInput ReadExpression

def Payload.domain (p : Payload) : ScalarType :=
  if p.item.isBoolean then .boolean else .integer p.item.componentBounds

def Payload.target (p : Payload) (index : Int) : Target :=
  if p.item.isBoolean then .boolean (p.item.booleanDescriptor.address index)
  else .integer (p.item.viewDescriptor.address index) p.item.componentBounds

def Payload.storageReady (p : Payload) (caller : Caller) (flow : Flow) : Bool :=
  if p.item.isBoolean then p.item.booleanDescriptor.writable caller.booleans
  else p.item.viewDescriptor.allCells caller.analysis.mutable &&
    (p.item.viewDescriptor.componentRanges caller.analysis.declared &&
      p.item.viewDescriptor.componentRanges flow.scalars)

def Payload.obligations (p : Payload) (caller : Caller) (static : Bodies) (flow : Flow) : List Obligation :=
  NativeInput.obligations p.subscript caller static flow (.integer p.indices) ++
    NativeInput.obligations p.value caller static flow p.domain ++
    [.scalar (.arrayIndex p.item.viewDescriptor p.indices)]

def Payload.check (p : Payload) (caller : Caller) (static : Bodies) (flow : Flow) : Option (List Obligation) :=
  if p.storageReady caller flow &&
      (p.subscript.value.term.check caller (checkAt (expressionActualOps caller) p.subscript.value.nested static)
        flow (.integer p.indices) &&
      (Integer.arrayIndexCheck p.item.viewDescriptor p.indices &&
      p.value.value.term.check caller (checkAt (expressionActualOps caller) p.value.value.nested static) flow p.domain)) then
    some (p.obligations caller static flow)
  else none

theorem Payload.checked {p caller static flow checks} (checked : Payload.check p caller static flow = some checks) :
    p.storageReady caller flow = true ∧
      p.subscript.value.term.check caller (checkAt (expressionActualOps caller) p.subscript.value.nested static)
        flow (.integer p.indices) = true ∧
      Integer.arrayIndexCheck p.item.viewDescriptor p.indices = true ∧
      p.value.value.term.check caller (checkAt (expressionActualOps caller) p.value.value.nested static) flow p.domain = true ∧
      checks = p.obligations caller static flow := by
  unfold check at checked
  split at checked
  · rename_i good
    have parts := Bool.and_eq_true_iff.mp good
    have operands := Bool.and_eq_true_iff.mp parts.2
    have tail := Bool.and_eq_true_iff.mp operands.2
    exact ⟨parts.1, operands.1, tail.1, tail.2, (Option.some.inj checked).symm⟩
  · contradiction

theorem Payload.discharged {p caller static flow checks} (checked : Payload.check p caller static flow = some checks) :
    Predicate.discharged checks = true := by
  obtain ⟨_, index, bounds, value, rfl⟩ := Payload.checked checked
  rw [obligations, Predicate.discharged_append, Predicate.discharged_append,
    (NativeInput.checked_schemas index).1, (NativeInput.checked_schemas value).1]
  simpa only [Predicate.discharged, List.all_cons, List.all_nil, Bool.and_true,
    Predicate.Obligation.discharge, Integer.Obligation.discharge, Bool.true_and] using bounds

def Payload.evaluate (p : Payload) (caller : Caller) (bodies : Bodies) (state : State) : Option (Target × ScalarFunctions.Value) := do
  let indexValue ← p.subscript.value.term.evaluate
    (evaluateAt (expressionActualOps caller) p.subscript.value.nested bodies) state
  match indexValue with
  | .integer index =>
    if p.item.bounds.Contains index then do
      let value ← p.value.value.term.evaluate
        (evaluateAt (expressionActualOps caller) p.value.value.nested bodies) state
      return (p.target index, value)
    else none
  | _ => none

theorem Payload.indexInside {p : Payload} {index : Int}
    (checked : Integer.arrayIndexCheck p.item.viewDescriptor p.indices = true)
    (inside : p.indices.Contains index) : p.item.bounds.Contains index := by
  have bounded := Integer.Obligation.discharge_sound (obligation := .arrayIndex p.item.viewDescriptor p.indices) checked
  have result := bounded index inside
  unfold ArrayBindings.Binding.viewDescriptor ArrayBindings.Binding.descriptor at result
  split at result <;> exact result

theorem Payload.targetChecked {p : Payload} {caller flow index}
    (ready : p.storageReady caller flow = true) (inside : p.item.bounds.Contains index)
    (nonempty : p.item.componentBounds.isEmpty = false) :
    (p.target index).check caller.analysis caller.booleans p.domain = true ∧
      (p.target index).after p.domain flow = flow := by
  by_cases flag : p.item.isBoolean = true
  · have writable : p.item.booleanDescriptor.writable caller.booleans = true := by
      simpa only [storageReady, flag, ↓reduceIte] using ready
    have canWrite := Boolean.ArrayDescriptor.writable_address writable inside
    simp only [target, domain, flag, ↓reduceIte, Target.check, canWrite, Target.after, and_self]
  · have parts : p.item.viewDescriptor.allCells caller.analysis.mutable = true ∧
        p.item.viewDescriptor.componentRanges caller.analysis.declared = true ∧
        p.item.viewDescriptor.componentRanges flow.scalars = true := by
      simpa [storageReady, flag] using ready
    have within : p.item.viewDescriptor.bounds.Contains index := by
      unfold ArrayBindings.Binding.viewDescriptor ArrayBindings.Binding.descriptor
      split <;> exact inside
    have writable := (Integer.ArrayDescriptor.allCells_iff _ _).mp parts.1 _
      (Integer.ArrayDescriptor.address_within within)
    have declared := (Integer.ArrayDescriptor.componentRanges_iff _ _).mp parts.2.1 index within
    have flowAt := (Integer.ArrayDescriptor.componentRanges_iff _ _).mp parts.2.2 index within
    have components : p.item.viewDescriptor.componentBounds = p.item.componentBounds := by
      unfold ArrayBindings.Binding.viewDescriptor ArrayBindings.Binding.descriptor
      split <;> rfl
    rw [components] at declared flowAt
    constructor
    · simp [target, domain, flag, Target.check, writable, declared,
        nonempty, Integer.Interval.included]
    · simp only [target, domain, flag, Bool.false_eq_true, ↓reduceIte, Target.after]
      apply Packages.flow_ext
      · rfl
      · funext cell
        by_cases same : cell = p.item.viewDescriptor.address index
        · subst cell; simp only [Integer.put, ↓reduceIte, flowAt]
        · simp only [Integer.put, same, ↓reduceIte]

/-- The complete nested operand checks yield the concrete target and value.
The component address is computed before either store changes. -/
theorem Payload.evaluated {p : Payload} {file caller indexStart valueStart static reached flow checks}
    (indexSource : PayloadFacts file caller indexStart p.subscript)
    (valueSource : PayloadFacts file caller valueStart p.value)
    (checked : p.check caller static flow = some checks)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    {state} (allowed : caller.Allows flow state) :
    ∃ index value, p.item.bounds.Contains index ∧ p.evaluate caller reached state = some (p.target index, value) ∧
      p.domain.Contains value := by
  obtain ⟨_, indexCheck, boundCheck, valueCheck, _⟩ := Payload.checked checked
  obtain ⟨indexValue, indexed, contained⟩ := NativeInput.checked_execution indexSource indexCheck same safe allowed
  cases indexValue with
  | boolean | array => contradiction
  | integer index =>
    have inside := p.indexInside boundCheck contained
    obtain ⟨value, evaluated, fits⟩ := NativeInput.checked_execution valueSource valueCheck same safe allowed
    exact ⟨index, value, inside, by simp [evaluate, indexed, inside, evaluated], fits⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
