module

public import Silver.ScalarInitializerSourceEntryChecks

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Compose Integer

/-- Closed headers allow only local Integer and Boolean declarations. The
native body table widens mutable Integer locals and keeps the captured bounds
of immutable locals, including those initialized by calls. The validity
bit accumulates queries from the original initializers. Every other
operation bit retains its header value. -/
structure ClosedDeclarationFrame (header state : ParserState) (facts : Facts) : Prop where
  fields : state = {header with
    position := state.position
    scalarNames := state.scalarNames
    booleanNames := state.booleanNames
    directUses := header.directUses.withValidityQuery state.directUses.validity
    directCallees := state.directCallees}
  ranges : ScalarExpression.ranges (ScalarExpression.bodyEnvironment state.scalarNames) = facts.body

theorem ClosedHeaderAt.emptyObjects {text outer arguments proc state}
    (header : ClosedHeaderAt text outer arguments proc state) :
    state.scalarNames = [] ∧ state.arrayNames.names = [] ∧ state.names = [] ∧ state.dynamicFirst = 0 := by
  cases header with
  | function parsed =>
    change (parametersAt _ _ _).scalarNames = _ ∧ (parametersAt _ _ _).arrayNames.names = _ ∧
      (parametersAt _ _ _).names = _ ∧ (parametersAt _ _ _).dynamicFirst = _
    rw [parametersAt_fields parsed]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | procedure parsed =>
    change (procedureHeaderParameters _ _ _).scalarNames = _ ∧ (procedureHeaderParameters _ _ _).arrayNames.names = _ ∧
      (procedureHeaderParameters _ _ _).names = _ ∧ (procedureHeaderParameters _ _ _).dynamicFirst = _
    rw [procedureHeaderParameters_fields parsed]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem closedReadKind {file arguments state before ctx s readers selected}
    (read : readStoredObject .closedLocal file arguments state before ctx s readers = some selected) :
    (∃ row, selected.val = .integer row) ∨ (∃ row, selected.val = .boolean row) := by
  unfold readStoredObject at read
  dsimp only at read
  split at read
  · cases read; exact .inl ⟨_, rfl⟩
  · split at read
    · cases read; exact .inr ⟨_, rfl⟩
    · contradiction

private theorem ClosedDeclarationFrame.declaredFields {header state facts}
    (base : ClosedDeclarationFrame header state facts) (position : Nat)
    (scalars : ScalarExpression.Environment) (bits : BooleanBindings.Environment) (effect : DeclarationEffects) :
    {state with
      position := position
      scalarNames := scalars
      booleanNames := bits
      directUses := state.directUses.withValidityQuery effect.queriesValidity
      directCallees := DeclarationEffects.accumulate state.directCallees effect} =
    {header with
      position := position
      scalarNames := scalars
      booleanNames := bits
      directUses := header.directUses.withValidityQuery (state.directUses.withValidityQuery effect.queriesValidity).validity
      directCallees := DeclarationEffects.accumulate state.directCallees effect} := by
  have accumulated : (header.directUses.withValidityQuery state.directUses.validity).withValidityQuery effect.queriesValidity =
      header.directUses.withValidityQuery (state.directUses.withValidityQuery effect.queriesValidity).validity := by
    change {header.directUses with validity := (header.directUses.validity || state.directUses.validity) || effect.queriesValidity} =
      {header.directUses with validity := header.directUses.validity || (state.directUses.validity || effect.queriesValidity)}
    rw [Bool.or_assoc]
  rw [← accumulated]
  exact congrArg (fun q : ParserState => {q with
    position := position
    scalarNames := scalars
    booleanNames := bits
    directUses := q.directUses.withValidityQuery effect.queriesValidity
    directCallees := DeclarationEffects.accumulate q.directCallees effect}) base.fields

private theorem ClosedDeclarationFrame.step {header file arguments state before ctx s readers selected}
    (base : ClosedDeclarationFrame header state before)
    (read : readStoredObject .closedLocal file arguments state before ctx s readers = some selected) :
    ClosedDeclarationFrame header (selected.val.control file state (s.caller ctx before))
      (selected.val.after file state s ctx before) := by
  rcases closedReadKind read with ⟨r, chosen⟩ | ⟨r, chosen⟩ <;> rw [chosen]
  · constructor
    · exact base.declaredFields r.following (state.scalarNames ++ [r.head.binding (s.caller ctx before) r.value])
        state.booleanNames (DeclarationEffects.ofSource (.integer r.value.original.value.term) r.value.original.value.entries)
    · change ScalarExpression.ranges (ScalarExpression.bodyEnvironment
          (state.scalarNames ++ [r.head.binding (s.caller ctx before) r.value])) =
        put before.body (state.scalarNames.length + 1)
          (some (if decide (r.head.constantAfter = 0) then r.head.constraint.bounds else r.value.bounds))
      simp only [ScalarExpression.bodyEnvironment, List.map_append, List.map_singleton, ScalarExpression.ranges_append]
      change put (ScalarExpression.ranges (ScalarExpression.bodyEnvironment state.scalarNames))
        ((ScalarExpression.bodyEnvironment state.scalarNames).length + 1) _ = _
      rw [base.ranges, ScalarExpression.bodyEnvironment_length]
      rfl
  · constructor
    · exact base.declaredFields r.following state.scalarNames (r.nextState file state).booleanNames
        (NativeBoolean.effects (some r.value))
    · exact base.ranges

theorem StoredObjectsAt.closedFrame {header file arguments ctx s readers state before result}
    (source : StoredObjectsAt .closedLocal file arguments ctx s readers state before result)
    (base : ClosedDeclarationFrame header state before) : ClosedDeclarationFrame header result.control result.facts := by
  induction source with
  | done => exact base
  | step _ _ read _ _ ih => exact ih (base.step read)

theorem ClosedHeaderAt.bodyRanges {file : OriginalFile} {arguments outer proc header s readers result}
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments proc header)
    (source : StoredObjectsAt .closedLocal file arguments closedContext s readers header emptyFacts result) :
    ClosedDeclarationFrame header result.control result.facts := by
  have initial : header.directUses.withValidityQuery header.directUses.validity = header.directUses := by
    change {header.directUses with validity := header.directUses.validity || header.directUses.validity} = _
    rw [Bool.or_self]
  apply source.closedFrame ⟨by rw [initial], ?_⟩
  rw [parsed.emptyObjects.1]
  funext i
  simp [ScalarExpression.bodyEnvironment, ScalarExpression.ranges, emptyFacts, initialFacts, emptyRanges] <;> omega

end Silver.ScalarFunctions.Initializers
