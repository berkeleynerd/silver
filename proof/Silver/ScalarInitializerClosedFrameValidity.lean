module

public import Silver.ScalarInitializerClosedBodyRanges

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Compose Integer Predicate

private theorem IntegerSourceAt.nextValid {file arguments state before ctx s integers read}
    (source : IntegerSourceAt file arguments state before ctx s integers read)
    (valid : Expressions.ValidState file.prefixBytes state) (ready : ScalarMetadata.HeaderReady state.scalarNames) :
    Expressions.ValidState file.prefixBytes (read.nextState (s.caller ctx before) state) ∧
    ScalarMetadata.HeaderReady (read.nextState (s.caller ctx before) state).scalarNames := by
  have head := IntegerHeader.prefix source.visible
  have span := newNameAllowed_span _ _ _ _ _ head.1
  have limit : read.head.name.after ≤ file.prefixBytes.length + 1 := by
    rw [source.header]; exact Expressions.model_name_valid _ _
  have declared : read.head.constraint.bounds.Bounded := by
    have visible := source.visible
    rw [source.header] at visible ⊢
    exact (IntegerHeader.constraint_source visible).bounded valid.2.2.2.2.2.2.2.1
  obtain ⟨nonempty, inside⟩ := Bool.and_eq_true_iff.mp source.included
  have inhab : read.value.bounds.isEmpty = false := by simpa only [Bool.not_eq_true'] using nonempty
  have ordered : read.value.bounds.lower ≤ read.value.bounds.upper := by
    simpa only [Interval.isEmpty, decide_eq_false_iff_not, Int.not_lt] using inhab
  simp only [Interval.included, inhab, Bool.false_or, decide_eq_true_eq] at inside
  have bounded : read.value.bounds.Bounded := by
    unfold Interval.Bounded InRange at *; omega
  let binding := read.head.binding (s.caller ctx before) read.value
  have old := valid.2.2.2.2.2.1
  have extended := ScalarExpression.validEnvironment_append old (Nat.lt_of_le_of_ne old.1 head.2.2.2)
    (item := binding) ⟨span.1, span.2, limit, bounded, declared, .inl ⟨rfl, rfl⟩⟩
  have cursor : read.following ≤ file.prefixBytes.length + 1 := by rw [source.semicolon]; exact fixedAfter_result_bound _ _ ";" false (by decide)
  exact ⟨⟨cursor, valid.2.1, valid.2.2.1, valid.2.2.2.1,
      valid.2.2.2.2.1, extended, valid.2.2.2.2.2.2⟩, ready.append (item := binding) inhab (fun _ => inside)⟩

private theorem BooleanSourceAt.nextValid {file arguments state before ctx s conditions read}
    (source : BooleanSourceAt file arguments state before ctx s conditions read)
    (valid : Expressions.ValidState file.prefixBytes state) : Expressions.ValidState file.prefixBytes (read.nextState file state) := by
  let parts := booleanDeclarationParts file.prefixBytes state
  have guards := source.ready
  simp only [booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at guards
  have span := newNameAllowed_span _ _ _ _ _ guards.1
  have space := Nat.lt_of_le_of_ne valid.booleans.1 guards.2.2.2.1
  have extended := BooleanBindings.valid_append valid.booleans space
    (item := {first := parts.first, after := parts.after, mutable := decide (parts.constantAfter = 0)})
    ⟨span.1, span.2, Expressions.model_name_valid _ _, .inl ⟨rfl, rfl⟩⟩
  have cursor : read.following ≤ file.prefixBytes.length + 1 := by rw [source.semicolon]; exact fixedAfter_result_bound _ _ ";" false (by decide)
  exact ⟨cursor, valid.2.1, valid.2.2.1, valid.2.2.2.1,
    valid.2.2.2.2.1, valid.2.2.2.2.2.1, valid.arrays, valid.2.2.2.2.2.2.2.1, extended, valid.2.2.2.2.2.2.2.2.2⟩

/-- Every accepted closed-local step preserves the native parser-state domain
and the nonempty Integer intervals required by header and body readers. -/
theorem StoredObjectsAt.closedValid {file arguments ctx s readers state before result}
    (source : StoredObjectsAt .closedLocal file arguments ctx s readers state before result)
    (valid : Expressions.ValidState file.prefixBytes state) (ready : ScalarMetadata.HeaderReady state.scalarNames) :
    Expressions.ValidState file.prefixBytes result.control ∧ ScalarMetadata.HeaderReady result.control.scalarNames := by
  induction source with
  | done => exact ⟨valid, ready⟩
  | @step state before selected tail _ _ read _ _ ih =>
    have selectedRead := selected.property
    rcases closedReadKind read with ⟨r, chosen⟩ | ⟨r, chosen⟩ <;> rw [chosen] at selectedRead ih
    · have next := (readIntegerDeclaration_iff.mp selectedRead).nextValid valid ready
      exact ih next.1 next.2
    · exact ih ((readBooleanDeclaration_iff.mp selectedRead).nextValid valid) ready

end Silver.ScalarFunctions.Initializers
