module

public import Silver.PositionNative
public import Silver.NamedExpressions
public import Silver.ScalarsNativeEquations
public import Silver.ProcedureBindingsSourceBridge

@[expose] public section

namespace Silver.ProcedureBindings.Native.Relative

/-- These are equations for the typed expression trees. Neither name
    helper calls out to another user-defined reader. Lowercase is the
    built-in interpretation in Named.Expressions.Number.eval. -/
structure Bodies (limit : Nat) (calls : Calls) (names : Named.Expressions.Calls) : Prop where
  equal : ∀ text, ValidText limit text → ∀ leftFirst leftAfter rightFirst rightAfter,
    NameSpan text leftFirst leftAfter → NameSpan text rightFirst rightAfter →
    calls.equalName text leftFirst leftAfter rightFirst rightAfter =
      Named.Expressions.equalBody.eval names {text, leftFirst, leftAfter, rightFirst, rightAfter}
  state : ∀ text, ValidText limit text → ∀ first after, first ≤ limit + 1 → after ≤ limit + 1 →
    calls.validNameState text first after =
      Named.Expressions.stateBody.eval names {text, first, after}
  empty : ∀ bounds, bounds.Bounded → calls.isEmpty bounds =
    Integer.Native.isEmptyBody.eval Integer.Native.Function.eval
      ({bounds} : Integer.Native.Context).locals

theorem state_meaning (names : Named.Expressions.Calls) (text : Source) (first after : Nat) :
    Named.Expressions.stateBody.eval names {text, first, after} =
      Native.validNameState text first after := by
  apply Bool.eq_iff_iff.mpr
  rw [Named.Expressions.state_denotation, Native.validNameState, decide_eq_true_eq]
  rfl

theorem bodies_iff (limit : Nat) (calls : Calls) (names : Named.Expressions.Calls) :
    Bodies limit calls names ↔ Primitives limit calls := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.empty⟩
    · intro text tv a b c d ab cd
      exact (h.equal text tv a b c d ab cd).trans (Named.Expressions.equal_denotation names
        {text, leftFirst := a, leftAfter := b, rightFirst := c, rightAfter := d} ab.2.1)
    · intro text tv a b ha hb
      exact (h.state text tv a b ha hb).trans (state_meaning names text a b)
  · intro h
    refine ⟨?_, ?_, h.isEmpty⟩
    · intro text tv a b c d ab cd
      exact (h.equalName text tv a b c d ab cd).trans (Named.Expressions.equal_denotation names
        {text, leftFirst := a, leftAfter := b, rightFirst := c, rightAfter := d} ab.2.1).symm
    · intro text tv a b ha hb
      exact (h.validNameState text tv a b ha hb).trans (state_meaning names text a b).symm

/-- Retain every definition equation, including the static postcondition
    relating the executable lookup to the ghost body. -/
structure Interpreted (limit : Nat) (calls : Calls) (names : Named.Expressions.Calls) : Prop where
  bodies : Bodies limit calls names
  definitions : Equations limit calls

theorem model (limit : Nat) (names : Named.Expressions.Calls) :
    Interpreted limit Native.modelCalls names :=
  ⟨(bodies_iff _ _ _).mpr (model_primitives limit), model_equations limit⟩

/-- At 4,096 all six equations and three primitive laws agree in both directions. -/
theorem current (calls : Calls) (names : Named.Expressions.Calls) :
    Interpreted 4096 calls names ↔ SourceBridge.InterpretedSource calls := by
  constructor
  · intro h
    have p := (bodies_iff _ _ _).mp h.bodies
    have d := h.definitions
    exact ⟨⟨p.equalName, p.validNameState, p.isEmpty⟩,
      ⟨d.unitUses, d.lookupModel, d.lookup, d.validMetadata, d.appendFormal, d.append⟩⟩
  · intro h
    have p := h.primitives
    have d := h.definitions
    exact ⟨(bodies_iff _ _ _).mpr ⟨p.equalName, p.validNameState, p.isEmpty⟩,
      ⟨d.unitUses, d.lookupModel, d.lookup, d.validMetadata, d.appendFormal, d.append⟩⟩

/-- Semantic metadata validity implies native typing. In particular, the
    formal window and both table capacities remain independent of limit. -/
theorem typed_of_valid {limit : Nat} {text : Source} {table : Metadata}
    (tv : ValidText limit text) (ok : ValidMetadata text table) : MetadataType limit table := by
  have size := tv.2
  have count := ok.2.1
  refine ⟨ok.1, count, ?_, ?_⟩
  · intro item mem
    obtain ⟨⟨_, lt, bound⟩, interval, _, _, typeBound⟩ := ok.2.2.1 _ mem
    exact ⟨by omega, by omega, interval, typeBound⟩
  · intro item mem
    have sig := ok.2.2.2 _ mem
    obtain ⟨_, lt, bound⟩ := sig.1
    refine ⟨by omega, by omega, ?_⟩
    by_cases zero : item.count = 0
    · have first := sig.2
      simp only [zero, ↓reduceIte] at first
      exact ⟨by omega, by omega⟩
    · obtain ⟨_, inRange, fits⟩ := sig.window zero
      omega

structure Correct (limit : Nat) (calls : Calls) : Prop where
  unitUses : ∀ owner procedures, MetadataType limit procedures →
    calls.unitUses owner procedures = ProcedureBindings.unitUses owner procedures
  validMetadata : ∀ text, ValidText limit text → ∀ procedures, MetadataType limit procedures →
    calls.validMetadata text procedures = decide (ValidMetadata text procedures)
  lookupModel : ∀ text, ValidText limit text → ∀ procedures, ValidMetadata text procedures →
    ∀ first after index, first ≤ text.length + 1 → after ≤ text.length + 1 →
    index ≤ procedures.items.length →
    calls.lookupModel text procedures first after index = lookupFrom text procedures first after index
  lookup : ∀ text, ValidText limit text → ∀ procedures, ValidMetadata text procedures →
    ∀ first after, first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls.lookup text procedures first after = ProcedureBindings.lookup text procedures first after
  appendFormal : ∀ procedures, MetadataType limit procedures → ∀ item, FormalType limit item →
    procedures.parameters.length < maxFormals →
    calls.appendFormal procedures item = ProcedureBindings.appendFormal procedures item
  append : ∀ procedures, MetadataType limit procedures → ∀ item, SignatureType limit item →
    procedures.items.length < maxProcedures →
    calls.append procedures item = ProcedureBindings.append procedures item
  canonical : ∀ text, ValidText limit text → ∀ a b c d, NameSpan text a b → NameSpan text c d →
    (calls.equalName text a b c d = true ↔
      Named.canonicalName text a b = Named.canonicalName text c d)

theorem complete {limit calls names} (h : Interpreted limit calls names) : Correct limit calls := by
  have p := (bodies_iff _ _ _).mp h.bodies
  have d := h.definitions
  refine ⟨fun owner table ht => (d.unitUses owner table ht).trans
    (Native.unitUses_denotation calls owner table),
    interpreted_validMetadata limit calls p d, interpreted_lookupModel limit calls p d,
    interpreted_lookup limit calls p d, interpreted_appendFormal limit calls d,
    interpreted_append limit calls d, ?_⟩
  intro text tv a b c e ab ce
  rw [p.equalName text tv a b c e ab ce]
  exact Named.equalName_iff text a b c e ab.1 (Nat.le_of_lt ab.2.1) ab.2.2
    ce.1 (Nat.le_of_lt ce.2.1) ce.2.2

/-- The precondition on a native caller tests the actual metadata gate.
    This direction recovers the semantic predicate needed by lookup. -/
theorem from_guard {limit calls} (h : Correct limit calls)
    {text : Source} (tv : ValidText limit text) {table : Metadata} (typed : MetadataType limit table)
    (ok : calls.validMetadata text table = true) (a b : Nat)
    (ha : a ≤ text.length + 1) (hb : b ≤ text.length + 1) :
    calls.lookup text table a b = ProcedureBindings.lookup text table a b ∧
    calls.lookup text table a b ≤ table.items.length := by
  rw [h.validMetadata text tv table typed, decide_eq_true_eq] at ok
  rw [h.lookup text tv table ok a b ha hb]
  exact ⟨rfl, lookup_bound text table a b⟩

end Silver.ProcedureBindings.Native.Relative
