module

public import Silver.ScalarInitializerStringSourceOperands

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence Occurrence.Mixed NativeText Compose Predicate OutputStatement ScalarReadEffects

private theorem image_head {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (caller : Caller) (checker : Checker) {p : Nat} {v : Mixed.Parsed TextReading}
    {head : TextHead text origin.names p .string} (found : readImageHead text origin.names p = some head)
    (reading : head.At g v) (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (positive : (ImageAtom.read text origin.names p (integer origin g bodies flow)).after ≠ 0)
    (exactLength : Exact (ImageAtom.read text origin.names p (integer origin g bodies flow)).toValueResult.lengthSummary) :
    ∃ shape, Leaf origin.names.names caller checker flow v.value.term.term
      (ImageAtom.read text origin.names p (integer origin g bodies flow)).toValueResult shape := by
  dsimp only [readImageHead] at found
  split at found
  · cases Option.some.inj found
    exact image_original origin g bodies flow caller checker _ reading covered positive exactLength
  · contradiction

private theorem image_fallback {text ctx p}
    (absent : (literalAt text (skipAt text p)).after = 0)
    (missing : ¬ ((IndexedAtom.headAt text ctx p).target ≠ 0 ∧ (IndexedAtom.headAt text ctx p).info.isCharacter = false ∧
      ScalarExpression.lookup text ctx.scalarNames (skipAt text p) (nameAfter text (skipAt text p)) = 0)) :
    stringHead text ctx p = readImageHead text ctx p := by
  rw [stringHead, dite_eq_right (missing_literal absent)]
  cases found : resolveTextName text ctx p with
  | none => rfl
  | some name =>
    obtain ⟨after, slot, info⟩ := resolved_fields name
    have hidden : ¬ name.info.isCharacter = false := by
      intro string
      have look : name.after = nameAfter text (skipAt text p) := after
      exact missing ⟨slot ▸ name.source.positive, info ▸ string, look ▸ name.source.unmasked⟩
    exact dite_eq_right hidden

/-- Recover the geometry of the selected Value_At branch from the physical
result and the leaf at that same original position. This accepts different
execution callers when they agree on the reached scalar components. -/
theorem value_original {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (caller : Caller) (checker : Checker) {p : Nat} {v : Mixed.Parsed TextReading}
    (source : (textAtoms text origin.names g .string).At p v) (bound : p ≤ text.length + 1)
    (metadata : NamesBoundsValid origin.names.names) (count : origin.names.names.length ≤ maxBindings)
    (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (positive : (ValueAtom.read text origin.names p (integer origin g bodies flow)).after ≠ 0)
    (size : (ValueAtom.read text origin.names p (integer origin g bodies flow)).staticLength ≤ maxSourceLength)
    (exactLength : Exact (ValueAtom.read text origin.names p (integer origin g bodies flow)).toValueResult.lengthSummary) :
    ∃ shape, Leaf origin.names.names caller checker flow v.value.term.term
      (ValueAtom.read text origin.names p (integer origin g bodies flow)).toValueResult shape := by
  let ctx := origin.names
  let h := IndexedAtom.headAt text ctx p
  let input := integer origin g bodies flow
  let quoted := literalAt text h.first
  let raw := ValueAtom.read text ctx p input
  change raw.after ≠ 0 at positive
  change raw.staticLength ≤ maxSourceLength at size
  change Exact raw.toValueResult.lengthSummary at exactLength
  change ∃ _, Leaf _ _ _ _ _ raw.toValueResult _
  obtain ⟨head, found, parsed⟩ := source
  change stringHead text ctx p = some head at found
  by_cases quote : quoted.after ≠ 0
  · have selected : raw = ⟨quoted, noReads⟩ := by
      simp only [raw, ValueAtom.read, ValueAtom.choose, ValueAtom.branches, ValueAtom.Branches.select, ValueAtom.Guard.test,
        ← show h = IndexedAtom.headAt text ctx p from rfl, ← show quoted = literalAt text h.first from rfl,
        decide_eq_true_eq, ite_eq_left quote]
    obtain ⟨bytes, after, start, inText, mark, original⟩ := (quotedValue_iff text p).mpr quote
    have endAt := Output.literalAt_complete original
    have nonzero : after ≠ 0 := by have := (Output.literalAt_bounds original).1; omega
    have admitted := And.intro start (And.intro inText (And.intro mark (endAt ▸ nonzero)))
    have decoded := Guarded.literalLength_decodes original
    rw [stringHead, dite_eq_left admitted] at found
    cases Option.some.inj found
    change (TextReading.literal (quotedBytes text (skipAt text p + 1))).parsed
      (Output.literalEnd text (skipAt text p + 1)) = v at parsed
    rw [quotedBytes_exact original, endAt] at parsed
    cases parsed
    have native : quoted = ⟨after, skipAt text p + 1, bytes.length, bytes.length, false, false, false, 0, 1,
        .singleton 1, .singleton bytes.length⟩ := by
      change literalAt text (skipAt text p) = _
      rw [literalAt, ite_eq_left admitted, endAt, decoded]
    rw [selected, native] at size ⊢
    exact StringReader.literal_leaf _ _ _ _ _ _ _ (List.all_eq_true.mpr (Output.literalAt_bounds original).2.2) size
  · have absent : (literalAt text (skipAt text p)).after = 0 := Classical.not_not.mp quote
    by_cases slice : h.target ≠ 0 ∧ h.info.isCharacter = false ∧ h.start ≠ 0
    · have selected : raw = IndexedAtom.read text ctx p false input := by
        simp only [raw, ValueAtom.read, ValueAtom.choose, ValueAtom.branches, ValueAtom.Branches.select, ValueAtom.Guard.test,
          ← show h = IndexedAtom.headAt text ctx p from rfl, ← show quoted = literalAt text h.first from rfl,
          decide_eq_true_eq, ite_eq_right quote, ite_eq_left slice]
      rw [selected] at positive exactLength ⊢
      have clear : IndexedAtom.tests.any (IndexedAtom.Test.eval text ctx p h false) = false := by
        apply Bool.eq_false_iff.mpr
        intro rejected
        exact positive (by rw [IndexedAtom.read, ite_eq_left rejected]; rfl)
      simp only [IndexedAtom.tests, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, IndexedAtom.Test.eval,
        decide_eq_false_iff_not, Classical.not_not] at clear
      obtain ⟨name, named, after, _, row⟩ := resolved_name slice.1 clear.2.2.2.1
      have string : name.info.isCharacter = false := by rw [row]; exact slice.2.1
      have opened : fixedAfter text name.after "(" false ≠ 0 := by rw [after]; exact slice.2.2
      rw [stringHead, dite_eq_right (missing_literal absent)] at found
      simp only [named, dite_eq_left string, dite_eq_right opened] at found
      split at found
      · cases Option.some.inj found
        exact slice_original origin g bodies flow caller checker name string _ _ _ parsed bound metadata count covered positive exactLength
      · contradiction
    · by_cases reference : h.target ≠ 0 ∧ h.info.isCharacter = false ∧ ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0
      · have selected : raw = ValueAtom.reference h := by
          simp only [raw, ValueAtom.read, ValueAtom.choose, ValueAtom.branches, ValueAtom.Branches.select, ValueAtom.Guard.test,
            ← show h = IndexedAtom.headAt text ctx p from rfl, ← show quoted = literalAt text h.first from rfl,
            decide_eq_true_eq, ite_eq_right quote, ite_eq_right slice, ite_eq_left reference]
        obtain ⟨name, named, after, slot, row⟩ := resolved_name reference.1 reference.2.2
        have string : name.info.isCharacter = false := by rw [row]; exact reference.2.1
        have plain : fixedAfter text name.after "(" false = 0 := by
          rw [after]
          exact Classical.byContradiction (fun opened => slice ⟨reference.1, reference.2.1, opened⟩)
        rw [stringHead, dite_eq_right (missing_literal absent)] at found
        simp only [named, dite_eq_left string, dite_eq_left plain, Option.some.injEq] at found
        cases found
        cases parsed
        have owned : ctx.names.get h.target = some h.info := by rw [← slot, ← row]; exact name.source.typed
        rw [selected]
        change ∃ _, Leaf _ _ _ _ (.reference name.target) _ _
        rw [slot]
        exact StringReader.reference_leaf caller checker flow h metadata count owned reference.2.1
      · have selected : raw = ImageAtom.read text ctx p input := by
          simp only [raw, ValueAtom.read, ValueAtom.choose, ValueAtom.branches, ValueAtom.Branches.select, ValueAtom.Guard.test,
            ← show h = IndexedAtom.headAt text ctx p from rfl, ← show quoted = literalAt text h.first from rfl,
            decide_eq_true_eq, ite_eq_right quote, ite_eq_right slice, ite_eq_right reference]
        rw [image_fallback absent reference] at found
        rw [selected] at positive exactLength ⊢
        exact image_head origin g bodies flow caller checker found parsed covered positive exactLength

end Silver.ScalarFunctions.Initializers.StringReader
