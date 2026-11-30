module

public import Silver.ScalarInitializerEntries
public import Silver.ScalarCallMixedExecution
public import Silver.ScalarCallMixedBooleanExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

def Scope.withEntries (s : Scope) (entries : List (Occurrence.Entry ExpressionActual)) : Scope :=
  {s with entries := entries}

def originalInteger (file : OriginalFile) (span : ApplicationUnits.Span) (s : Scope) (i : Nat) (m : Bool)
    (domain : Interval) (reading : Mixed.CheckedInteger) : Declaration :=
  ⟨file.site span, s.withEntries reading.original.value.entries, .integer i m domain, reading.original.value.term⟩

theorem entry_inside_declaration {file : OriginalFile} {caller : Caller} {embed : α → ExpressionActual}
    {p : Nat} {parsed : Mixed.Parsed α} (original : Mixed.Facts file caller embed p parsed)
    {span : ApplicationUnits.Span} (within : file.Contains span) (starts : span.first < p) (ends : parsed.after ≤ span.after) :
    ∀ e ∈ parsed.value.entries, e.key.site.Nested (file.site span) := by
  intro e member
  obtain ⟨unit, start, progress, finish⟩ := original.inside e member
  have begins : file.first ≤ span.first := within.1
  simp only [OriginalFile.site] at start finish
  exact ⟨unit, by change span.first - (file.first - 1) < _; omega, progress,
    Nat.le_trans finish (Nat.sub_le_sub_right ends _)⟩

/-- An admitted mixed Integer reading supplies the exact term, its occurrence
table, the earlier selected bodies and the inferred interval used by this row.
The only added range check is containment in the declaration's constraint. -/
theorem original_integer_row {file : OriginalFile} {span : ApplicationUnits.Span} (s : Scope)
    {ctx : EntryContext} {before : Facts} {g : Mixed.Grammar file.prefixBytes IntegerOperand}
    {p i : Nat} (m : Bool) {domain : Interval} {reading : Mixed.CheckedInteger}
    (within : file.Contains span) (starts : span.first < p) (bounded : p ≤ file.prefixBytes.length + 1)
    (ends : reading.original.after ≤ span.after) (source : g.Original (s.caller ctx before) ExpressionActual.integer)
    (locals : DefinitionsChecked [] s.definitions) (packages : SummaryRoutinesSafeFrom ctx.schema .empty s.packages)
    (placed : i ≤ ArrayBindings.scalarLimit ∧ before.captured i = none)
    (accepted : Mixed.checkInteger g (s.caller ctx before) (selectedBodies s.catalog s.definitions s.packages (initialState ctx.schema))
      p (s.flow ctx before) = some reading)
    (included : (!reading.bounds.isEmpty && reading.bounds.included domain) = true) :
    let d := originalInteger file span s i m domain reading
    g.At p reading.original ∧ Mixed.Facts file (s.caller ctx before) ExpressionActual.integer p reading.original ∧
      d.Form ctx before ∧ d.admit ctx before = some reading.bounds := by
  obtain ⟨parsed, parsedAt, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨bounds, inferred, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have originalAt := (g.recognizes bounded).mp parsedAt
  have original := source (Nat.le_trans within.1 (Nat.le_of_lt starts)) bounded originalAt
  refine ⟨originalAt, original, ⟨⟨locals, packages, original.readable⟩, trivial, placed, trivial,
    entry_inside_declaration original within starts ends⟩, ?_⟩
  change captureInteger (checkAt (expressionActualOps (s.caller ctx before)) parsed.value.entries
    (selectedBodies s.catalog s.definitions s.packages (initialState ctx.schema))) (s.flow ctx before) domain parsed.value.term = some bounds
  unfold captureInteger
  rw [inferred]
  exact ite_eq_left included

theorem original_integer_evaluation (file : OriginalFile) (span : ApplicationUnits.Span) (s : Scope)
    (ctx : EntryContext) (before : Facts) (i : Nat) (m : Bool) (domain : Interval) (reading : Mixed.CheckedInteger)
    (args : Inputs) (stores : Stores) :
    (originalInteger file span s i m domain reading).read args stores =
      reading.evaluate (s.caller ctx before) (selectedBodies s.catalog s.definitions s.packages args.globals)
        (s.state args stores) := by
  change reading.original.value.term.evaluate ((s.withEntries reading.original.value.entries).evaluator args.globals)
    (s.state args stores) = _
  rw [Scope.evaluator_with_caller _ _ (s.caller ctx before)]
  rfl

def originalBoolean (file : OriginalFile) (span : ApplicationUnits.Span) (s : Scope) (i : Nat) (m : Bool)
    (reading : Mixed.CheckedBoolean) : Declaration :=
  ⟨file.site span, s.withEntries reading.original.value.entries, .boolean i m, reading.original.value.term⟩

theorem original_boolean_row {file : OriginalFile} {span : ApplicationUnits.Span} (s : Scope)
    {ctx : EntryContext} {before : Facts} {g : Mixed.Grammar file.prefixBytes BooleanOperand}
    {p i : Nat} (m : Bool) {reading : Mixed.CheckedBoolean}
    (within : file.Contains span) (starts : span.first < p) (bounded : p ≤ file.prefixBytes.length + 1)
    (ends : reading.original.after ≤ span.after) (source : g.Original (s.caller ctx before) ExpressionActual.boolean)
    (locals : DefinitionsChecked [] s.definitions) (packages : SummaryRoutinesSafeFrom ctx.schema .empty s.packages)
    (fresh : before.booleans.initialized i = false)
    (accepted : Mixed.checkBoolean g (s.caller ctx before) (selectedBodies s.catalog s.definitions s.packages (initialState ctx.schema))
      p (s.flow ctx before) = some reading) :
    let d := originalBoolean file span s i m reading
    g.At p reading.original ∧ Mixed.Facts file (s.caller ctx before) ExpressionActual.boolean p reading.original ∧
      d.Form ctx before ∧ d.admit ctx before = some () := by
  obtain ⟨parsed, parsedAt, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨flows, analyzed, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have originalAt := (g.recognizes bounded).mp parsedAt
  have original := source (Nat.le_trans within.1 (Nat.le_of_lt starts)) bounded originalAt
  refine ⟨originalAt, original, ⟨⟨locals, packages, original.readable⟩, original.term, fresh, trivial,
    entry_inside_declaration original within starts ends⟩, ?_⟩
  exact Option.map_eq_some_iff.mpr ⟨flows, analyzed, rfl⟩

theorem original_boolean_evaluation (file : OriginalFile) (span : ApplicationUnits.Span) (s : Scope)
    (ctx : EntryContext) (before : Facts) (i : Nat) (m : Bool) (reading : Mixed.CheckedBoolean)
    (args : Inputs) (stores : Stores) :
    (originalBoolean file span s i m reading).read args stores =
      reading.evaluate (s.caller ctx before) (selectedBodies s.catalog s.definitions s.packages args.globals)
        (s.state args stores) := by
  change reading.original.value.term.evaluate ((s.withEntries reading.original.value.entries).evaluator args.globals)
    (s.state args stores) = _
  rw [Scope.evaluator_with_caller _ _ (s.caller ctx before)]
  rfl

theorem boolean_snapshot (before : Facts) (stores : Stores) (caller : Caller) (i : Nat) (m : Bool)
    (rhs : BooleanOperand) (value : Bool) :
    let t := Target.boolean i m
    let next := t.installFacts before caller rhs ()
    let after := t.installStores stores value
    next.booleans.initialized i = true ∧ next.booleans.mutable i = m ∧
      next.captured = before.captured ∧ after.frame.booleans i = value := by
  simp [Target.installFacts, Target.installStores]

/-- Read the actual stored scalar at a successful declaration,
whether its source is static or a call. A mutable object keeps the full
constraint for the body; its captured interval is used until entry. -/
theorem integer_snapshot (before : Facts) (stores : Stores) (caller : Caller) (i : Nat) (m : Bool)
    (declared valueBounds : Interval) (rhs : IntegerOperand) (value : Int) :
    let t := Target.integer i m declared
    let next := t.installFacts before caller rhs valueBounds
    let after := t.installStores stores value
    next.captured i = some valueBounds ∧ next.body i = some (if m then declared else valueBounds) ∧
      next.scalars.static i = (!m && rhs.isStatic caller.analysis.static) ∧ after.frame.integers i = value := by
  simp [Target.installFacts, Target.installStores, put]

theorem singleton_snapshot {s : Scope} {ctx before args stores} (entry : Inputs.Fits args ctx)
    (fitting : Facts.Fits before args stores) (ready : s.Ready ctx (s.caller ctx before))
    {declared : Interval} {rhs : IntegerOperand} {k : Int}
    (admitted : captureInteger (s.checker ctx (s.caller ctx before)) (s.flow ctx before) declared rhs = some (.singleton k)) :
    rhs.evaluate (s.evaluator args.globals) (s.state args stores) = some k := by
  obtain ⟨_, value, read, inside⟩ := captureInteger_sound (Scope.agrees ready entry) (s.allowed entry fitting) admitted
  rwa [(Interval.singleton_contains _ _).mp inside] at read

theorem integer_call_nonstatic (before : Facts) (caller : Caller) (i : Nat) (m : Bool) (declared valueBounds : Interval)
    (rhs : IntegerOperand) {key : Key} (call : key ∈ rhs.calls) :
    ((Target.integer i m declared).installFacts before caller rhs valueBounds).scalars.static i = false := by
  simp [Target.installFacts, put, rhs.call_nonstatic caller.analysis.static call]

end Silver.ScalarFunctions.Initializers
