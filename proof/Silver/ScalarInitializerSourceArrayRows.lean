module

public import Silver.ArrayBindingsNativeExpressions
public import Silver.ScalarInitializerSourceAggregateChecks
public import Silver.ScalarInitializerSourceExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer ArrayBindings

/-- The native metadata and the ordered facts refer to the same physical
pool. Previously allocated cells can contain arbitrary endpoint pairs. -/
structure StoredArrayPrefix (text : Source) (state : Compose.ParserState) (facts : Facts) : Prop where
  used : state.arrayNames.used = facts.used
  environment : (ArrayBindings.Native.CellEnvironment.mk state.arrayNames.table state.arrayNames.used facts.cells).Valid text

private theorem StoredArrayPrefix.prior {text state facts} (allocation : StoredArrayPrefix text state facts)
    (scalars : StoredScalarPrefix state facts) {old : ArrayBindings.Binding}
    (member : old ∈ state.arrayNames.names) :
    ValidBinding old ∧ old.offset + old.length ≤ state.arrayNames.used :=
  ⟨(allocation.environment.1.member_valid member).2.1.1,
    allocation.environment.2 old member (scalars.mode old member)⟩

theorem StoredArrayPrefix.integer_fresh {text state facts} (allocation : StoredArrayPrefix text state facts)
    (scalars : StoredScalarPrefix state facts) (parts : Compose.ArrayDeclarationParts) :
    (Target.integerArray (parts.binding state)).FreshArray facts := by
  intro cell inside
  have start : scalarLimit + 1 + state.arrayNames.used ≤ cell := inside.1
  have absent : covers facts.integerArrays cell = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨old, member, occupied⟩ := (covers_iff _ _).mp found
    rw [← scalars.arrays] at member
    obtain ⟨valid, allocated⟩ := allocation.prior scalars (mem_integerNames.mp member).1
    have last : cell < scalarLimit + 1 + old.offset + old.descriptor.length := occupied.2
    rw [binding_descriptor_length valid] at last
    omega
  rw [scalars.captured.high cell (by omega)]
  simp only [capturedCell, absent, Bool.false_eq_true, ↓reduceIte, emptyRanges]

theorem StoredArrayPrefix.boolean_fresh {text state facts} (allocation : StoredArrayPrefix text state facts)
    (scalars : StoredScalarPrefix state facts) (bits : StoredBooleanPrefix state facts) (parts : Compose.ArrayDeclarationParts) :
    (Target.booleanArray (parts.binding state)).FreshArray facts := by
  intro cell inside
  have start : BooleanBindings.maxBindings + 1 + state.arrayNames.used ≤ cell := inside.1
  have absent : (booleanNames state.arrayNames.names).any
      (fun old => decide (old.booleanDescriptor.ContainsCell cell)) = false := by
    apply List.any_eq_false.mpr
    intro old member
    intro found
    have occupied := of_decide_eq_true found
    obtain ⟨valid, allocated⟩ := allocation.prior scalars (mem_booleanNames.mp member).1
    have last : cell < BooleanBindings.maxBindings + 1 + old.offset + old.booleanDescriptor.length := occupied.2
    rw [binding_booleanDescriptor_length valid] at last
    omega
  have outside : ¬(0 < cell ∧ cell ≤ state.booleanNames.length) := by have h := bits.count; omega
  rw [← bits.analysis]
  simp only [booleanAnalysis, absent, Bool.false_or, BooleanBindings.analysis, outside, decide_false]

def arrayFollowing (text : Source) (position : Nat) :=
  Compose.fixedAfter text (Compose.fixedAfter text position ")" false) ";" false

private theorem AggregateValuesAt.closed {file : OriginalFile} {g : Mixed.Grammar file.prefixBytes α}
    {check : Component α → Option β} {n p out start} (source : AggregateValuesAt g check n p out)
    (first : file.first ≤ start) (opening : start < p) (bound : p ≤ file.prefixBytes.length + 1)
    (advanced : start < arrayFollowing file.prefixBytes out.after) :
    let span : ApplicationUnits.Span := ⟨start, arrayFollowing file.prefixBytes out.after⟩
    file.Contains span ∧ ComponentsAt (file := file) span g (out.rows.map Prod.fst) := by
  have semi : arrayFollowing file.prefixBytes out.after ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
  have close : Compose.fixedAfter file.prefixBytes out.after ")" false ≠ 0 := Compose.fixedAfter_nonzero semi
  have right := Compose.Expressions.model_fixed_advances file.prefixBytes _ ")" false (source.extent bound).2.1 (by decide) close
  have last := Compose.Expressions.model_fixed_advances file.prefixBytes _ ";" false
    (Compose.fixedAfter_result_bound _ _ ")" false (by decide)) (by decide) semi
  exact ⟨⟨first, advanced, Compose.fixedAfter_result_bound _ _ ";" false (by decide)⟩,
    source.components bound opening (Nat.le_of_lt (Nat.lt_trans right last))⟩

/-- The source binding chooses the offset and array kind. The successful fold
supplies each captured interval and the original expressions for execution. -/
theorem AggregateValuesAt.integer_row {file : OriginalFile} {state : Compose.ParserState} {before : Facts} {ctx : EntryContext} {s : Scope}
    {parts : Compose.ArrayDeclarationParts} {g : Mixed.Grammar file.prefixBytes IntegerOperand} {p out}
    (source : AggregateValuesAt g (integerComponentCheck (s.caller ctx before) (s.earlier (initialState ctx.schema))
      (s.flow ctx before) parts.componentBounds) parts.length p out)
    (first : file.first ≤ state.position) (opening : state.position < p) (bound : p ≤ file.prefixBytes.length + 1)
    (advanced : state.position < arrayFollowing file.prefixBytes out.after) (original : g.Original (s.caller ctx before) ExpressionActual.integer)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) (scalars : StoredScalarPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before) (kind : parts.isBoolean = false)
    (valid : ValidBinding (parts.binding state)) :
    let d := originalIntegerArray file ⟨state.position, arrayFollowing file.prefixBytes out.after⟩ s (parts.binding state)
      (out.rows.map Prod.fst)
    d.Form ctx before ∧ d.admit ctx before = some (out.rows.map Prod.snd) := by
  obtain ⟨within, components⟩ := source.closed first opening bound advanced
  have tables := components.tables within original
  have placed : (Target.integerArray (parts.binding state)).Placed before ((out.rows.map Prod.fst).map Component.term) := by
    exact ⟨kind, rfl, allocation.used, by simpa only [List.length_map, Compose.ArrayDeclarationParts.binding] using source.length,
      (binding_descriptor_length valid).symm, valid.2.2.2.1⟩
  exact ⟨original_integer_array_form s tables earlier placed (allocation.integer_fresh scalars parts),
    source.integer_checks (Nat.le_trans first (Nat.le_of_lt opening)) bound original⟩

theorem AggregateValuesAt.boolean_row {file : OriginalFile} {state : Compose.ParserState} {before : Facts} {ctx : EntryContext} {s : Scope}
    {parts : Compose.ArrayDeclarationParts} {g : Mixed.Grammar file.prefixBytes BooleanOperand} {p out}
    (source : AggregateValuesAt g (booleanComponentCheck (s.caller ctx before) (s.earlier (initialState ctx.schema))
      (s.flow ctx before)) parts.length p out)
    (first : file.first ≤ state.position) (opening : state.position < p) (bound : p ≤ file.prefixBytes.length + 1)
    (advanced : state.position < arrayFollowing file.prefixBytes out.after) (original : g.Original (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before) (kind : parts.isBoolean = true)
    (valid : ValidBinding (parts.binding state)) :
    let d := originalBooleanArray file ⟨state.position, arrayFollowing file.prefixBytes out.after⟩ s (parts.binding state)
      (out.rows.map Prod.fst)
    d.Form ctx before ∧ d.admit ctx before = some () := by
  obtain ⟨within, components⟩ := source.closed first opening bound advanced
  have tables := components.tables within original
  have placed : (Target.booleanArray (parts.binding state)).Placed before ((out.rows.map Prod.fst).map Component.term) := by
    exact ⟨kind, rfl, allocation.used, by simpa only [List.length_map, Compose.ArrayDeclarationParts.binding] using source.length,
      (binding_booleanDescriptor_length valid).symm, valid.2.2.2.1⟩
  refine ⟨original_boolean_array_form s tables earlier placed (allocation.boolean_fresh scalars bits parts), ?_⟩
  exact ite_eq_left (source.boolean_checks (Nat.le_trans first (Nat.le_of_lt opening)) bound original)

end Silver.ScalarFunctions.Initializers
