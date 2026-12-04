module

public import Silver.PredicateLoopProperties
public import Silver.PredicateConditionFlowValidity
public import Silver.PredicateFlowWidening

@[expose] public section

namespace Silver.Predicate
open Compose

attribute [local irreducible] ScalarExpression.read

namespace ScalarMetadata
open ScalarExpression

theorem environment_ranges_bounded {text : Source} {names : Environment}
    (environment : ValidEnvironment text names) : (ranges names).Bounded := by
  intro index bounds found
  unfold ranges at found
  split at found
  · rename_i active
    cases found
    have within : index - 1 < names.length := by omega
    have valid := environment.2 names[index - 1] (List.getElem_mem within)
    simpa only [binding, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within, Option.getD_some] using valid.2.2.2.1
  · contradiction

theorem FlowReady.widen {text : Source} {names : Environment} {declarations : Nat} {flow : ActiveFlow}
    (_base : ContextReady names declarations elaborating) (ready : FlowReady names declarations flow)
    (environment : ValidEnvironment text names) : FlowReady names declarations (ActiveFlow.widen names flow) := by
  have model := ActiveFlow.widen_flow_model names declarations flow ready.compatible.count
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply overlayCompatible_of_preserved ready.compatible
      ((ActiveFlow.widen_count names flow ready.compatible.count).trans ready.compatible.count)
    intro index positive bounded immutable _declared _fixed
    rw [model]
    simp only [analysis, Integer.Analysis.widen, bodyEnvironment_mutability, mutability, positive, bounded, and_self,
      decide_true, Bool.true_and, immutable, Bool.false_eq_true, ↓reduceIte]
  · rw [model]
    exact Integer.Analysis.widen_bounded ready.bounded (environment_ranges_bounded (bodyEnvironment_valid environment))
  · rw [model]
    exact Integer.Analysis.widen_refines ready.contained
  · intro index bounds needed found
    rw [model] at found
    change (if mutability (bodyEnvironment names) index then (ranges (bodyEnvironment names)) index else flow.model.scalars index) = some bounds at found
    rw [bodyEnvironment_mutability] at found
    split at found
    · rename_i mutable
      obtain ⟨incoming, present, included⟩ := ready.contained index bounds found
      have nonempty := ready.mutableNonempty index incoming mutable present
      apply Integer.Interval.contains_nonempty (included incoming.lower ?_)
      simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not] at nonempty
      exact ⟨Int.le_refl _, by omega⟩

    · exact ready.nonempty index bounds needed found

theorem ContextReady.append_immutable {names : Environment} {declarations : Nat} {elaborating : Bool}
    (base : ContextReady names declarations elaborating) (item : Binding) (immutable : item.mutable = false)
    (space : names.length + 1 ≤ ArrayBindings.scalarLimit) :
    ContextReady (names ++ [item]) declarations elaborating where
  body mode := bodyReady_append_immutable (base.body mode) immutable
  size := by simpa only [List.length_append, List.length_singleton] using space
  count := by simp only [List.length_append, List.length_singleton]; have := base.count; omega
  declarationsNonempty index positive declared := by
    rw [binding_append_old names item index positive (Nat.le_trans declared base.count)]
    exact base.declarationsNonempty index positive declared
  mutableBounds index positive bounded mutable := by
    by_cases old : index ≤ names.length
    · rw [binding_append_old names item index positive old] at mutable ⊢
      exact base.mutableBounds index positive old mutable
    · have fresh : index = names.length + 1 := by
        simp only [List.length_append, List.length_singleton] at bounded
        omega
      subst index
      simp only [binding_append_new, immutable, Bool.false_eq_true] at mutable

theorem flowBounds_append_immutable (names : Environment) (item : Binding)
    (immutable : item.mutable = false) :
    flowBounds (names ++ [item]) = Integer.put (flowBounds names) (names.length + 1) (some item.bounds) := by
  simp only [flowBounds, bodyEnvironment, List.map_append, List.map_cons, List.map_nil]
  rw [ranges_append]
  simp only [List.length_map, bodyBinding, immutable, Bool.false_eq_true, ↓reduceIte]

theorem FlowReady.append_immutable {names : Environment} {declarations : Nat} {flow : ActiveFlow}
    (base : ContextReady names declarations elaborating) (ready : FlowReady names declarations flow)
    (item : Binding) (immutable : item.mutable = false) (typed : item.bounds.Bounded) :
    FlowReady (names ++ [item]) declarations (flow.append item.bounds) := by
  have model := ActiveFlow.append_model flow item.bounds
  have count := ready.compatible.count
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp only [ActiveFlow.append_count, count, List.length_append, List.length_singleton], ?_⟩
    intro index positive _bounded isImmutable declared fixed
    have oldBound := Nat.le_trans declared base.count
    rw [binding_append_old names item index positive oldBound] at isImmutable fixed ⊢
    have within : index - 1 < flow.values.length := by
      change flow.values.length = names.length at count
      omega
    simpa only [ActiveFlow.append, List.getD_eq_getElem?_getD,
      List.getElem?_append_left within] using
      ready.compatible.immutable index positive oldBound isImmutable declared fixed
  · rw [model]
    exact Integer.Ranges.put_bounded ready.bounded typed
  · rw [model]
    change Integer.Ranges.Refines (Integer.put flow.model.scalars (flow.count + 1) (some item.bounds))
      (flowBounds (names ++ [item]))
    rw [flowBounds_append_immutable names item immutable, count]
    exact Integer.Ranges.put_refines ready.contained
  · intro index bounds needed found
    have positive : 0 < index := by
      by_cases zero : index = 0
      · simp [zero, ActiveFlow.model] at found
      · exact Nat.pos_of_ne_zero zero
    rw [model] at found
    change Integer.put flow.model.scalars (flow.count + 1) (some item.bounds) index = some bounds at found
    have old : index ≠ names.length + 1 := by
      intro fresh
      rcases needed with writable | declared
      · simp only [mutability_append, Integer.put, fresh, ↓reduceIte, immutable, Bool.false_eq_true] at writable
      · have := base.count
        omega
    have original : NonemptySlot names declarations index := by
      rcases needed with writable | ⟨declared, wide⟩
      · exact Or.inl (by simpa only [mutability_append, Integer.put, old, ↓reduceIte] using writable)
      · exact Or.inr ⟨declared, by simpa only [binding_append_old names item index positive (Nat.le_trans declared base.count)] using wide⟩
    exact ready.nonempty index bounds original (by simpa only [Integer.put, count, old, ↓reduceIte] using found)

end ScalarMetadata

theorem nativeLoopInner_baseReady {context : ParseContext}
    (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
    (header : LoopHeader) (space : context.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit) :
    ScalarMetadata.ContextReady (loopInner context header).scalarNames (loopInner context header).declarationCount
      (loopInner context header).elaborating :=
  base.append_immutable _ rfl space

theorem loopHeader_flowReady {text : Source} {context : ParseContext} {scan : BodyScan}
    (arrays : ArrayBindings.ValidTable text context.arrayTable)
    (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
    (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount scan.facts)
    (environment : ScalarExpression.ValidEnvironment text context.scalarNames)
    (positive : (loopHeader text context scan).entry.position ≠ 0) :
    ScalarMetadata.FlowReady (loopInner context (loopHeader text context scan)).scalarNames
      (loopInner context (loopHeader text context scan)).declarationCount
      (loopHeader text context scan).entry.facts := by
  have typed := loopHeader_bounds_bounded arrays positive
  let header := loopHeader text context scan
  let item : ScalarExpression.Binding :=
    {first := header.first, after := header.after, bounds := header.bounds, isStatic := false, declaredBounds := header.bounds, mutable := false}
  exact (ScalarMetadata.FlowReady.append_immutable base
    (ScalarMetadata.FlowReady.widen base ready environment) item rfl typed).withPath _

theorem loopAfterFlow_flowReady {text : Source} {context : ParseContext} {before : ActiveFlow}
    (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
    (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount before)
    (environment : ScalarExpression.ValidEnvironment text context.scalarNames)
    (after : ActiveFlow) (lower upper : Integer.Interval) :
    ScalarMetadata.FlowReady context.scalarNames context.declarationCount
      (loopAfterFlow context before after lower upper) := by
  unfold loopAfterFlow
  dsimp only
  split
  · exact ready.withPath _
  · exact (ScalarMetadata.FlowReady.widen base ready environment).withPath _

theorem loopAfterHeader_flowReady {text : Source} {context : ParseContext} {before : ActiveFlow}
    (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
    (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount before)
    (environment : ScalarExpression.ValidEnvironment text context.scalarNames)
    (after : ActiveFlow) (header : LoopHeader) :
    ScalarMetadata.FlowReady context.scalarNames context.declarationCount
      (loopAfterHeader context before after header) := by
  unfold loopAfterHeader
  split
  · exact (ScalarMetadata.FlowReady.widen base ready environment).withPath _
  · exact loopAfterFlow_flowReady base ready environment _ _ _

end Silver.Predicate
