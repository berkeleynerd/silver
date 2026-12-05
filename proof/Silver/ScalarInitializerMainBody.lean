module

public import Silver.ScalarInitializerReachedReaders
public import Silver.ScalarCallMixedStatements

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Predicate Compose Packages Integer ArrayBindings

private theorem StoredPrefix.scalarBodyFits {file ctx state facts args stores}
    (prefixRows : StoredPrefix file ctx state facts) (fit : facts.Fits args stores) :
    Integer.Fits (ScalarExpression.ranges (ScalarExpression.bodyEnvironment state.scalarNames)) stores.frame.integers := by
  intro i bounds found
  by_cases active : 0 < i ∧ i ≤ state.scalarNames.length
  · have captured := fit.captured i (ScalarExpression.binding state.scalarNames i).bounds
      ((prefixRows.scalars.scalars i (Nat.le_trans active.2 prefixRows.scalars.count)).symm.trans
        (by simp only [ScalarExpression.ranges, ite_eq_left active]))
    have declared := (prefixRows.reader.scalars.binding i active.1 active.2).2
    simp only [ScalarExpression.ranges, ScalarExpression.bodyEnvironment_length, ite_eq_left active,
      ScalarExpression.bodyEnvironment_binding, Option.some.injEq] at found
    subst bounds
    cases mutable : (ScalarExpression.binding state.scalarNames i).mutable with
    | false => simpa only [ScalarExpression.bodyBinding, mutable, Bool.false_eq_true, ↓reduceIte] using captured
    | true =>
      simp only [ScalarExpression.bodyBinding, mutable, ↓reduceIte]
      exact ⟨Int.le_trans (declared mutable).1 captured.1, Int.le_trans captured.2 (declared mutable).2⟩
  · simp only [ScalarExpression.ranges, ScalarExpression.bodyEnvironment_length, ite_eq_right active,
      reduceCtorEq] at found

/-- At begin, every stored Integer array component is widened to its declared
subtype. Its value remains the actual element installed by this execution. -/
theorem StoredPrefix.bodyFits {file ctx state facts args stores} (prefixRows : StoredPrefix file ctx state facts)
    (fit : facts.Fits args stores) :
    Integer.Fits (ArrayBindings.viewRanges state.arrayNames.names [] false
      (ScalarExpression.ranges (ScalarExpression.bodyEnvironment state.scalarNames))) stores.frame.integers := by
  rw [viewRanges_stored prefixRows.scalars.mode, integerRanges, prefixRows.scalars.arrays]
  intro cell bounds found
  unfold ArrayBindings.ranges at found
  split at found
  · rename_i covered
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at found
    subst bounds
    unfold componentRange
    cases selected : facts.integerArrays.find? (fun item => decide (item.descriptor.ContainsCell cell)) with
    | none =>
      have missing := List.find?_eq_none.mp selected
      obtain ⟨item, member, inside⟩ := (covers_iff _ _).mp covered
      exact False.elim (missing item member (by simp only [inside, decide_true]))
    | some item =>
      have inside : item.descriptor.ContainsCell cell := of_decide_eq_true (List.find?_some (p := fun (row : ArrayBindings.Binding) => decide (row.descriptor.ContainsCell cell)) selected)
      have atCell : cell - item.descriptor.base < item.descriptor.length ∧
          item.descriptor.base + (cell - item.descriptor.base) = cell := by
        simp only [Integer.ArrayDescriptor.ContainsCell] at inside
        omega
      obtain ⟨within, actual⟩ := fit.arrays item (List.mem_of_find?_eq_some selected) _ atCell.1
      apply Interval.normalize_contains
      have projected : item.componentBounds.Contains
          (item.descriptor.project stores.frame.integers (item.bounds.lower + ((cell - item.descriptor.base : Nat) : Int))) :=
        ⟨Int.le_trans within.2.1 actual.1, Int.le_trans actual.2 within.2.2⟩
      change item.componentBounds.Contains
        (item.descriptor.project stores.frame.integers (item.descriptor.bounds.lower + ((cell - item.descriptor.base : Nat) : Int))) at projected
      simpa only [Integer.ArrayDescriptor.project, Integer.ArrayDescriptor.address_offset, atCell.2] using projected
  · exact prefixRows.scalarBodyFits fit cell bounds found

def mainRuntime (args : Inputs) (stores : Stores) : Mixed.Statements.Runtime :=
  ⟨⟨args.globals, stores.frame⟩, fun i => (stores.texts i).bytes, args.input, args.valid, []⟩

private theorem mainPath (schema : StateSchema) (option : Option Source) (raw : Arguments.Runtime.Arguments) :
    (Predicate.initialFacts option.isSome).Allows (sourceMainInputs schema option raw).valid
      (sourceMainInputs schema option raw).input.length false := by
  cases option with
  | none => exact entryContext_allows false
  | some fallback =>
    change (PathFacts.Context.initial maxSourceLength).Allows (Arguments.Runtime.inputIsValid raw) (Compose.selected fallback raw).length false
    cases eq : Arguments.Runtime.inputIsValid raw with
    | true => exact PathFacts.Context.initial_valid (Compose.selected_domain fallback raw).1 _
    | false =>
      rw [show Compose.selected fallback raw = [] from Arguments.Runtime.invalid_initializer_empty raw fallback eq]
      exact PathFacts.Context.initial_invalid _ _

/-- The scanner's actual body entry uses this invocation's String and Character
values, selected process argument, and the initialized mutable and immutable
Integer, Boolean and array stores. -/
theorem ObjectElaboration.mainInvocation {file schema globals bits option raw initial start result rawChecks}
    (valid : StateSchema.Valid schema)
    (elaboration : ObjectElaboration file (mainContext schema globals bits (Option.isSome option)) initial
      (sourceMainInputs schema option raw) start result rawChecks) :
    ∃ stores, executeDeclarations (sourceMainInputs schema option raw) start result.rows = some stores ∧
      (mainRuntime (sourceMainInputs schema option raw) stores).Fits (contextOf ⟨result.control, false, false⟩) localLayout schema
        ((contextOf ⟨result.control, false, false⟩).flow (bodyOf ⟨result.control, false, false⟩).facts) := by
  obtain ⟨stores, ran, fit, _, _⟩ := elaboration.execution
  have prefixRows := elaboration.prefixAtBegin
  have ranges := prefixRows.bodyFits fit
  have args := sourceMainInputs_fit valid globals bits option raw
  refine ⟨stores, ran, args.globals, ranges, ?_, ⟨?_, ?_⟩, by simp [mainRuntime]⟩
  · have strings := fit.texts.shape
    rw [prefixRows.texts.names, (TextNames.ofBindings_describes prefixRows.texts.metadata).shape_eq] at strings
    exact strings
  · change (Predicate.initialFacts (decide (result.control.dynamicFirst ≠ 0) || false)).Allows _ _ false
    rw [Bool.or_false, prefixRows.reader.arguments]
    exact mainPath schema option raw
  · change Integer.Fits (ArrayBindings.viewRanges result.control.arrayNames.names [] false
      (ActiveFlow.initial (ScalarExpression.bodyEnvironment result.control.scalarNames) _).model.scalars) _
    rw [ActiveFlow.initial_model]
    exact ranges

end Silver.ScalarFunctions.Initializers
