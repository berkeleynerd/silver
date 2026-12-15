module

public import Silver.ProtectedSpecificationExecution

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

/-- The trace records the objects returned by the original initializer reader,
in declaration order. A rejecting iteration retains its in-out metadata. -/
inductive ComponentReads (reader : BooleanElaboration.Native.Reader) (text : Source) :
    State → List ObjectResult → SpecificationResult → Prop
  | rejected {state info} (step : componentStep (modelReaders reader) text state = .rejected info) :
      ComponentReads reader text state [] (rejectedSpecification info)
  | finished {state result} (step : componentStep (modelReaders reader) text state = .finished result) :
      ComponentReads reader text state [] result
  | next {state following items result}
      (step : componentStep (modelReaders reader) text state = .next following)
      (tail : ComponentReads reader text following items result) :
      ComponentReads reader text state (readComponent reader text state.inner state.info :: items) result

theorem component_trace (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    ∃ items, ComponentReads reader text state items (readComponents reader text state) := by
  rw [readComponents]
  split
  · exact ⟨[], .rejected ‹_›⟩
  · exact ⟨[], .finished ‹_›⟩
  · rename_i following step
    obtain ⟨items, got⟩ := component_trace reader text following
    exact ⟨_, .next step got⟩
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := component_progress (reader := reader) (text := text) (state := state) ‹_›
  omega

private theorem finish_states (text : Source) (state : State) :
    (finish text state).info.states = state.info.states := by
  dsimp only [finish, finishWith]
  split <;> rfl

/-- Each earlier component advances the actual scope. The literal witness
identifies the reader invocation and its precise pre-declaration frame. -/
inductive LiteralInPrefix (reader : BooleanElaboration.Native.Reader) (text : Source) :
    State → ObjectResult → Prop
  | here {state following}
      (step : componentStep (modelReaders reader) text state = .next following)
      (literal : LiteralAt text state.inner (readComponent reader text state.inner state.info)) :
      LiteralInPrefix reader text state (readComponent reader text state.inner state.info)
  | later {state following object}
      (step : componentStep (modelReaders reader) text state = .next following)
      (tail : LiteralInPrefix reader text following object) :
      LiteralInPrefix reader text state object

/-- A successful private part installed exactly the initializer/name/type
records from its consumed declarations. No unobserved private cell is supplied
by the execution theorem. -/
theorem ComponentReads.accepted {reader text state items result}
    (trace : ComponentReads reader text state items result) (success : result.exports.position ≠ 0) :
    result.info.states = state.info.states ++ items.map ApplicationPackageBodies.stateDeclaration ∧
    ∀ object ∈ items, object.constantObject = false ∧ LiteralInPrefix reader text state object := by
  induction trace with
  | rejected => exact False.elim (success rfl)
  | @finished state result step =>
    dsimp only [componentStep] at step
    split at step
    · cases step
      exact ⟨by simpa only [List.append_nil, List.map_nil] using finish_states text state, by simp⟩
    · split at step <;> try contradiction
      split at step <;> contradiction
  | @next state following items result step tail ih =>
    obtain ⟨variableObject, literal, _, _, _, fields, _⟩ := accepted_component step
    obtain ⟨cells, rest⟩ := ih success
    constructor
    · simpa only [fields, modelReaders, List.append_assoc, List.cons_append, List.nil_append, List.map_cons] using cells
    · intro object member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨variableObject, .here step literal⟩
      · obtain ⟨mutableCell, origin⟩ := rest _ member
        exact ⟨mutableCell, .later step origin⟩

end Silver.Packages.ProtectedObjects.Specification
