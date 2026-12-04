module

public import Silver.ScalarInitializerStringIntegerAtoms
public import Silver.ScalarInitializerStringLengths

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence Occurrence.Mixed NativeText Compose ScalarExpression.Native
open Predicate Integer OutputStatement
open ScalarExpression (SymbolAt)

def integer {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) := integerResult origin bodies flow (g.read p)

private theorem original_integer {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) {p : Nat} {v : Mixed.Parsed IntegerOperand}
    (bound : p ≤ text.length + 1) (source : g.At p v) (present : (integer origin g bodies flow p).after ≠ 0) :
    IntegerAt g origin bodies flow p v (integer origin g bodies flow p) := by
  obtain ⟨w, read⟩ := integer_at g origin bodies flow bound present
  have same := Option.some.inj (((g.recognizes bound).mpr source).symm.trans ((g.recognizes bound).mpr read.source))
  cases same
  exact read

private theorem capture {text : Source} {origin : ReadEffects.Context} {g : Grammar text IntegerOperand}
    {bodies flow p v raw checker} (source : IntegerAt g origin bodies flow p v raw)
    (nonempty : raw.bounds.isEmpty = false) (covered : v.value.term.infer
      (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow = v.value.term.infer checker flow) :
    captureInteger checker flow .full v.value.term = some raw.bounds := by
  have bounded := inferred_bounded source.inferred
  have included : raw.bounds.included .full = true := by simp [Interval.included, Interval.full, bounded.1.1, bounded.2.2]
  simp [captureInteger, ← covered, source.inferred, nonempty, included]

/-- A positive Image result reuses the source-selected Integer occurrence,
its checked range, and the original closing parenthesis. -/
theorem image_original {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (caller : Caller) (checker : Checker) {p start : Nat} {v : Mixed.Parsed TextReading}
    (head : ImagePrefixAt text origin.names p start) (reading : (TextHead.image start head).At g v)
    (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (positive : (ImageAtom.read text origin.names p (integer origin g bodies flow)).after ≠ 0)
    (exactLength : Exact (ImageAtom.read text origin.names p (integer origin g bodies flow)).toValueResult.lengthSummary) :
    ∃ shape, Leaf origin.names.names caller checker flow v.value.term.term
      (ImageAtom.read text origin.names p (integer origin g bodies flow)).toValueResult shape := by
  obtain ⟨operand, original, after, _, rfl⟩ := reading
  let input := integer origin g bodies flow
  let endAt := fixedAfter text (input start).after ")" false
  have chosen := (ImageAtom.prefix_iff ..).mp head
  have advances : p < endAt := by
    apply Nat.lt_of_not_ge
    intro fail
    simp only [ImageAtom.read, chosen.1, Bool.false_eq_true, ↓reduceIte, chosen.2] at positive
    exact positive (ite_eq_left fail ▸ rfl)
  have present : (input start).after ≠ 0 := by
    intro zero
    have endZero : endAt = 0 := by simp [endAt, zero, fixedAfter]
    omega
  have parsed := original_integer origin g bodies flow head.bounded original present
  have raw := ImageAtom.accepted head input (show fixedAfter text (input start).after ")" false = endAt from rfl) advances
  change Exact (ImageAtom.read text origin.names p input).toValueResult.lengthSummary at exactLength
  rw [raw] at exactLength
  have nonempty : (input start).bounds.isEmpty = false := exactLength.2
  let c : Component IntegerOperand := ⟨start, operand⟩
  have found := capture parsed nonempty (covered c List.mem_cons_self)
  change ∃ _, Leaf _ _ _ _ (.image operand.value.term) (ImageAtom.read text origin.names p input).toValueResult _
  rw [raw]
  exact image_leaf _ _ _ _ _ _ _ (inferred_bounded parsed.inferred) nonempty found exactLength.1

/-- Invert the four rejecting tests of the physical slice; each post-Integer
cursor is the one the delimiter or closing parenthesis actually consumed. -/
theorem slice_result {text ctx p} (input : Nat → FullResult)
    (positive : (IndexedAtom.read text ctx p false input).after ≠ 0) :
    let h := IndexedAtom.headAt text ctx p
    let lo := input h.start
    let mark := fixedAfter text lo.after ".." false
    let hi := input mark
    let stop := fixedAfter text hi.after ")" false
    lo.after ≠ 0 ∧ lo.bounds.isEmpty = false ∧ mark ≠ 0 ∧ hi.after ≠ 0 ∧ hi.bounds.isEmpty = false ∧
      StringIndexing.sliceCheck h.info.firstIndex (BindingInfo.objectBounds h.info).length lo.bounds hi.bounds = true ∧
      IndexedAtom.read text ctx p false input = IndexedAtom.sliceResult h.target stop lo hi := by
  dsimp only
  unfold IndexedAtom.read at positive
  dsimp only at positive
  split at positive
  · exact False.elim (positive rfl)
  rename_i header
  split at positive
  · exact False.elim (positive rfl)
  rename_i low
  simp only [Bool.false_eq_true, ↓reduceIte] at positive
  split at positive
  · exact False.elim (positive rfl)
  rename_i mark
  split at positive
  · exact False.elim (positive rfl)
  rename_i bounds
  split at positive
  · exact False.elim (positive rfl)
  rename_i size
  have loOk := Bool.eq_false_iff.mpr (fun empty => low (Or.inr empty))
  have tests := (of_decide_eq_false (show IndexedAtom.rejectsSlice .. = false from Bool.eq_false_iff.mpr bounds))
  have hiOk := Bool.eq_false_iff.mpr (fun empty => tests (Or.inr (Or.inl empty)))
  refine ⟨fun zero => low (.inl zero), loOk, mark, ?_, hiOk, ?_, ?_⟩
  · intro zero
    exact positive (by change fixedAfter text _ ")" false = 0; rw [zero]; rfl)
  · simp only [Interval.isEmpty, decide_eq_false_iff_not] at loOk hiOk
    apply decide_eq_true
    change _ ∧ _ ∧ _ ∧ (_ ∨ (_ ∧ _))
    simp only [BindingInfo.objectBounds, StringObjectBounds.Bounds.length]
    omega
  · simp only [IndexedAtom.read, ite_eq_right header, ite_eq_right low, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right mark, ite_eq_right bounds, ite_eq_right size]

theorem slice_original {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (caller : Caller) (checker : Checker) {p start : Nat} {v : Mixed.Parsed TextReading}
    (name : ResolvedTextName text origin.names p) (string : name.info.isCharacter = false)
    (fixed : name.info.dynamic = false) (opened : SymbolAt text name.after 40 start)
    (marks : GroupScan.contains text start .indexRange = true)
    (reading : (TextHead.slice name start string fixed opened marks).At g v) (bound : p ≤ text.length + 1)
    (metadata : NamesBoundsValid origin.names.names) (count : origin.names.names.length ≤ maxBindings)
    (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (positive : (IndexedAtom.read text origin.names p false (integer origin g bodies flow)).after ≠ 0)
    (exactLength : Exact (IndexedAtom.read text origin.names p false (integer origin g bodies flow)).toValueResult.lengthSummary) :
    ∃ shape, Leaf origin.names.names caller checker flow v.value.term.term
      (IndexedAtom.read text origin.names p false (integer origin g bodies flow)).toValueResult shape := by
  obtain ⟨a, left, sep, mid, b, right, after, _, _, rfl⟩ := reading
  let input := integer origin g bodies flow
  have advance := (name.source.extent bound).1
  have startBound := symbol_extent (name.source.extent bound).2 opened
  obtain ⟨id, row, cursor, _⟩ := IndexedAtom.head_selected name.source fixed string opened
    (Nat.lt_trans advance startBound.1) (element := false) (by simp [marks])
  obtain ⟨lo, lower, _, hi, upper, accept, raw⟩ := slice_result input positive
  rw [cursor, row, id] at *
  have parsedLo := original_integer origin g bodies flow startBound.2 left lo
  obtain ⟨delim, _⟩ := (punctuation_iff (by decide)).mp mid
  have same : fixedAfter text (input start).after ".." false = sep := parsedLo.cursor ▸ delim
  rw [same] at hi upper accept raw
  have parsedHi := original_integer origin g bodies flow (rangeAfter_extent (g.bounds startBound.2 left).2 mid).2 right hi
  let ca : Component IntegerOperand := ⟨start, a⟩
  let cb : Component IntegerOperand := ⟨sep, b⟩
  have lc := capture parsedLo lower (covered ca List.mem_cons_self)
  have hc := capture parsedHi upper (covered cb (List.mem_cons_of_mem _ List.mem_cons_self))
  change Exact (IndexedAtom.read text origin.names p false input).toValueResult.lengthSummary at exactLength
  change ∃ _, Leaf _ _ _ _ (.slice name.target a.value.term b.value.term) (IndexedAtom.read text origin.names p false input).toValueResult _
  rw [raw] at exactLength ⊢
  exact slice_leaf caller checker flow _ _ _ _ _ _ metadata count name.source.typed fixed string
    (inferred_bounded parsedLo.inferred) (inferred_bounded parsedHi.inferred) lc hc accept exactLength.1

end Silver.ScalarFunctions.Initializers.StringReader
