module

public import Silver.ScalarArrayAssignmentOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects ScalarExpression.Native

def formalOf (item : ArrayBindings.Binding) : FunctionBindings.Formal :=
  ⟨0, 0, if item.isBoolean then .boolean else .integer, item.componentBounds, 0⟩

def run (boolean : Bool) (i : Input) (r : Readers i.text) : ApplicationScan :=
  if boolean then booleanRun i r else integerRun i r

private structure Observations (i : Input) (r : Readers i.text) (boolean : Bool) (calls : NativeInput.Calls)
    (rhs : NativeInput.Result) : Prop where
  present : i.target ≠ 0
  mutable : i.item.mutable = true
  kind : i.item.isBoolean = boolean
  indexAfter : (i.indexAt r).after ≠ 0
  count : (i.indexAt r).operands ≠ ScalarExpression.maxOperands
  contains : ArrayBindings.contains i.item (i.indexAt r).bounds = true
  value : NativeInput.implementation.eval calls (formalOf i.item) (valueStart i.text (i.indexAt r)) = rhs
  advances : i.scan.scan.position < rhs.after
  stored : run boolean i r = i.install rhs.after (i.indexAt r).reads rhs.reads

attribute [local irreducible] NativeInput.callsAt NativeInput.readAt reachedSource ReadEffects.complete

private theorem observations {file : OriginalFile} (s : Sources file) (ctx catalog before boolean)
    (positive : (run boolean (inputAt file ctx catalog before) s.readers).scan.position ≠ 0) :
    let i := inputAt file ctx catalog before
    let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary before.scan.facts
      (s.model [] ctx) (s.bodies catalog) (s.lengths [] ctx)
    ∃ rhs, Observations i s.readers boolean calls rhs := by
  let i := inputAt file ctx catalog before
  let p := valueStart file.prefixBytes (i.indexAt s.readers)
  let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary before.scan.facts
    (s.model [] ctx) (s.bodies catalog) (s.lengths [] ctx)
  cases boolean with
  | false =>
    obtain ⟨present, mutable, kind, indexAfter, count, contains, later, nonempty, lower, upper, stored⟩ :=
      integer_observations (i := i) (r := s.readers) positive
    change before.scan.position < (calls.integer p).after at later
    have advances := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) later)
    have nonzero : p ≠ 0 := by
      intro zero
      rw [zero] at later
      have reject : calls.integer 0 = fullInvalid := integer_zero ..
      rw [reject] at later
      exact Nat.not_lt_zero _ later
    have valid : (calls.integer p).bounds.isEmpty = false := nonempty
    have limits : i.item.componentBounds.lower ≤ (calls.integer p).bounds.lower ∧
        (calls.integer p).bounds.upper ≤ i.item.componentBounds.upper := ⟨lower, upper⟩
    have fits : (calls.integer p).bounds.included i.item.componentBounds = true := by
      simp [Integer.Interval.included, valid, limits]
    refine ⟨⟨(calls.integer p).after, (calls.integer p).reads⟩, present, mutable, kind, indexAfter, count,
      contains, ?_, later, stored⟩
    change NativeInput.implementation.eval calls (formalOf i.item) p = _
    simp [NativeInput.implementation, NativeInput.Body.eval, NativeInput.Branch.eval, formalOf, kind, nonzero, advances, valid, fits]
  | true =>
    obtain ⟨present, kind, mutable, indexAfter, count, contains, later, stored⟩ :=
      boolean_observations (i := i) (r := s.readers) positive
    change before.scan.position < (calls.boolean p).1.after at later
    have advances := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) later)
    have nonzero : p ≠ 0 := by
      intro zero
      rw [zero] at later
      have reject : (calls.boolean 0).1.after = 0 := condition_zero ..
      rw [reject] at later
      exact Nat.not_lt_zero _ later
    refine ⟨⟨(calls.boolean p).1.after, (calls.boolean p).2⟩, present, mutable, kind, indexAfter, count,
      contains, ?_, later, stored⟩
    change NativeInput.implementation.eval calls (formalOf i.item) p = _
    simp [NativeInput.implementation, NativeInput.Body.eval, NativeInput.Branch.eval, formalOf, kind, nonzero, advances]

attribute [local semireducible] NativeInput.callsAt

/-- A positive array body supplies both original operands at its written
cursors, its complete effect update and the entry choice for Basic_Body.
The incoming scope and flow are those of the enclosing statement dispatcher. -/
theorem original_reading {file : OriginalFile} (s : Sources file) {ctx catalog before} (boolean : Bool)
    (flow : s.model [] ctx = ctx.flow)
    (started : file.first ≤ before.scan.position) (bounded : before.scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount before.scan.facts)
    (within : before.scan.facts.path.Bounded)
    (positive : (run boolean (inputAt file ctx catalog before) s.readers).scan.position ≠ 0) :
    ∃ r : ArrayWrite.Reading, ArrayWrite.At file ctx catalog (s.bodies catalog) (s.lengths [] ctx) before.scan r ∧
      r.kind = (if boolean then .booleanArrayAssignment else .arrayAssignment) ∧ before.scan.position < r.value.after ∧
      run boolean (inputAt file ctx catalog before) s.readers = r.finish ctx catalog before := by
  let i := inputAt file ctx catalog before
  let p := arrayIndexStart file.prefixBytes before.scan
  let e : ReadEffects.Context := ⟨ctx, catalog, none⟩
  let g := (reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow (s.bodies catalog) (s.lengths [] ctx)).integer .noElements before.scan.facts
  obtain ⟨rhs, seen⟩ := observations s ctx catalog before boolean positive
  have native : i.indexAt s.readers = integerResult e (s.bodies catalog) (ctx.flow before.scan.facts) (g.read p) := by
    change integerResult e _ ((s.model [] ctx) before.scan.facts)
      (((reachedSource file ctx catalog ⟨0, 0⟩ (s.model [] ctx) (s.bodies catalog) (s.lengths [] ctx)).integer .noElements before.scan.facts).read p) = _
    rw [flow]
    rfl
  have live : (i.indexAt s.readers).after ≠ 0 := seen.indexAfter
  have opened : p ≠ 0 := by
    intro zero
    apply live
    change ((NativeInput.callsAt file ctx catalog {NativeInput.ordinary with mode := .noElements} before.scan.facts
      (s.model [] ctx) (s.bodies catalog) (s.lengths [] ctx)).integer p).after = 0
    rw [zero, integer_zero]
    rfl
  have positions := index_range started bounded opened
  rw [native] at live
  obtain ⟨idx, checked, found, maxCount, projected⟩ := original_integer g e _ _ p live
  have indexEq := native.trans projected
  have count : (i.indexAt s.readers).operands ≠ ScalarExpression.maxOperands := seen.count
  have contains : ArrayBindings.contains i.item (i.indexAt s.readers).bounds = true := seen.contains
  rw [indexEq] at count contains
  have indexRange := g.bounds positions.2 ((g.recognizes positions.2).mp found)
  let q := valueStart file.prefixBytes (i.indexAt s.readers)
  have value : NativeInput.implementation.eval
      (NativeInput.callsAt file ctx catalog NativeInput.ordinary before.scan.facts ctx.flow (s.bodies catalog) (s.lengths [] ctx))
      (formalOf i.item) q = rhs := by
    have source := seen.value
    rw [flow] at source
    exact source
  have rhsLive := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) seen.advances)
  have assigned : q ≠ 0 := by
    intro zero
    rw [zero] at value
    exact rhsLive (congrArg NativeInput.Result.after value).symm
  have valuePos := value_range (file := file) (index := i.indexAt s.readers)
    (by rw [indexEq]; exact Nat.le_trans positions.1 (Nat.le_of_lt indexRange.1))
    (by rw [indexEq]; exact indexRange.2) assigned
  obtain ⟨v, valueRead, valueAfter, valueReads⟩ := original_input valuePos.2 rhsLive value
  let r : ArrayWrite.Reading := ⟨i.item, idx, v⟩
  have sameStart : r.valueStart file.prefixBytes = q := by
    unfold q
    rw [indexEq]
    rfl
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, seen.present, seen.mutable, checked, contains, Nat.lt_of_le_of_ne maxCount count, ?_,
      positions.1, positions.2, sameStart ▸ valuePos.1, sameStart ▸ valuePos.2, compatible, within⟩
    rw [sameStart]
    exact valueRead
  · change (if i.item.isBoolean then _ else _) = _
    rw [seen.kind]
  · change before.scan.position < v.after
    rw [valueAfter]
    exact seen.advances
  · change run boolean i s.readers = _
    rw [seen.stored, indexEq, ← valueAfter, ← valueReads]
    rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
