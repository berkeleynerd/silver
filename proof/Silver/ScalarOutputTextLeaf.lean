module

public import Silver.ScalarOutputOperandTrace
public import Silver.ScalarOutputValueAtom
public import Silver.ScalarCallTextOperandCounts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Compose Initializers Predicate ScalarReadEffects

/-- These two native fields feed the enclosing scanner's nonliteral check
and cumulative operand budget. Both use the original source leaf. -/
structure LeafFields (v : Parsed TextReading) (atom : NativeText.Atom) : Prop where
  named : atom.nonliteralSeen = v.value.term.term.nonliteral
  operands : atom.operands = textOperandCount v.value.term.term

/-- A single native atom and its typed reading at the same source position.
The caller chooses the checker used for any embedded Integer operands. -/
structure LeafAt {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand)
    (origin : ReadEffects.Context) (checker : Checker) (flow : Flow) (kind : TextKind)
    (p : Nat) (v : Parsed TextReading) (atom : NativeText.Atom) : Prop where
  source : (textAtoms text ctx g kind).At p v
  cursor : atom.after = v.after
  length : v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx) checker flow =
    some atom.toValueResult.lengthSummary
  mask : atom.reads = textReads origin v
  fields : LeafFields v atom

theorem LeafAt.part {text ctx g origin checker flow p v atom}
    (leaf : LeafAt (text := text) ctx g origin checker flow .string p v atom)
    (closed : ¬ ∃ n, ScalarExpression.SymbolAt text p 40 n) :
    Parts ctx g origin checker flow .primary p v [⟨p, atom⟩] :=
  .atom _ closed leaf.source rfl leaf.cursor ⟨leaf.length, leaf.mask⟩

theorem quoted_leaf {text : Source} {ctx : ParseContext} (g : Grammar text IntegerOperand)
    (origin : ReadEffects.Context) (checker : Checker) (flow : Flow) (p : Nat)
    (present : (literalAt text (skipAt text p)).after ≠ 0)
    (capacity : (literalAt text (skipAt text p)).staticLength ≤ maxSourceLength) :
    ∃ v, LeafAt ctx g origin checker flow .string p v ⟨literalAt text (skipAt text p), noReads⟩ := by
  obtain ⟨bytes, after, first, bounded, quote, literal⟩ := (quotedValue_iff text p).mpr present
  have stop := Output.literalAt_complete literal
  have nonzero : after ≠ 0 := by have extent := (Output.literalAt_bounds literal).1; omega
  have admitted := And.intro first (And.intro bounded (And.intro quote (stop ▸ nonzero)))
  have size := Guarded.literalLength_decodes literal
  have value : literalAt text (skipAt text p) = ⟨after, skipAt text p + 1, bytes.length, bytes.length,
      false, false, false, 0, 1, .singleton 1, .singleton bytes.length⟩ := by
    rw [literalAt, ite_eq_left admitted, stop, size]
  have limit : bytes.length ≤ maxSourceLength := by rwa [value] at capacity
  have printable := List.all_eq_true.mpr (Output.literalAt_bounds literal).2.2
  refine ⟨(TextReading.literal bytes).parsed after, ?_, ?_, ?_, ?_, ?_⟩
  · change ∃ head, stringHead text ctx p = some head ∧ head.At g _
    rw [stringHead, dite_eq_left admitted]
    exact ⟨_, rfl, by change (TextReading.literal _).parsed _ = _; rw [quotedBytes_exact literal, stop]⟩
  · rw [value]; rfl
  · rw [value]
    change ((TextTerm.literal bytes).check (TextNames.ofBindings ctx.names) (callerAt ctx) checker flow).map TextEstimate.length = _
    simp [TextTerm.check, printable, limit, TextEstimate.fixed, StringObjectBounds.Bounds.canonical_length,
      LengthSummary.ofExact, Bindings.Bound.summary, ValueResult.lengthSummary]
  · exact (unionReads_empty_left _ noReads_canonical).symm
  · rw [value]
    exact ⟨rfl, rfl⟩

theorem missing_literal {text : Source} {p : Nat} (missing : (literalAt text (skipAt text p)).after = 0) :
    ¬ (skipAt text p ≠ 0 ∧ skipAt text p ≤ text.length ∧ Cursor.byteAt text (skipAt text p) = 34 ∧
      Output.literalEnd text (skipAt text p + 1) ≠ 0) := by
  intro test
  rw [literalAt, ite_eq_left test] at missing
  exact test.2.2.2 missing

theorem resolved_name {text : Source} {ctx : ParseContext} {p : Nat}
    (target : (NativeText.IndexedAtom.headAt text ctx p).target ≠ 0)
    (visible : ScalarExpression.lookup text ctx.scalarNames (skipAt text p) (nameAfter text (skipAt text p)) = 0) :
    ∃ name, resolveTextName text ctx p = some name ∧
      name.after = (NativeText.IndexedAtom.headAt text ctx p).after ∧
      name.target = (NativeText.IndexedAtom.headAt text ctx p).target ∧
      name.info = (NativeText.IndexedAtom.headAt text ctx p).info := by
  obtain ⟨_, _, info, found, _⟩ := lookupName_found target
  dsimp only [NativeText.IndexedAtom.headAt] at target ⊢
  rw [resolveTextName, dite_eq_left ⟨target, visible⟩]
  split
  · rename_i absent; rw [absent] at found; contradiction
  · rename_i row got
    exact ⟨_, rfl, rfl, rfl, by simp only [got, Option.getD_some]⟩

theorem string_name_leaf {text : Source} {ctx : ParseContext} (g : Grammar text IntegerOperand)
    (origin : ReadEffects.Context) (checker : Checker) (flow : Flow) (p : Nat)
    (names : NamesBoundsValid ctx.names) (noQuote : (literalAt text (skipAt text p)).after = 0)
    (typed : (NativeText.IndexedAtom.headAt text ctx p).info.isCharacter = false)
    (target : (NativeText.IndexedAtom.headAt text ctx p).target ≠ 0)
    (plain : (NativeText.IndexedAtom.headAt text ctx p).start = 0)
    (visible : ScalarExpression.lookup text ctx.scalarNames (skipAt text p) (nameAfter text (skipAt text p)) = 0) :
    ∃ v, LeafAt ctx g origin checker flow .string p v (NativeText.ValueAtom.reference (NativeText.IndexedAtom.headAt text ctx p)) := by
  obtain ⟨name, found, after, slot, info⟩ := resolved_name target visible
  have unindexed : fixedAfter text name.after "(" false = 0 := by rw [after]; exact plain
  have string : name.info.isCharacter = false := by rw [info]; exact typed
  have valid := names _ _ name.source.typed
  refine ⟨(TextReading.reference name.target).parsed name.after, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩
  · change ∃ head, stringHead text ctx p = some head ∧ head.At g _
    rw [stringHead, dite_eq_right (missing_literal noQuote)]
    simp only [found, dite_eq_left string, dite_eq_left unindexed]
    exact ⟨_, rfl, rfl⟩
  · exact after.symm
  · change (((TextTerm.reference name.target).check (TextNames.ofBindings ctx.names) (callerAt ctx) checker flow).map
      TextEstimate.length) = some (NativeText.ValueAtom.reference _).toValueResult.lengthSummary
    cases dynamic : name.info.dynamic with
    | false =>
      have size := BindingInfo.boundsValid_length valid dynamic
      simp [TextTerm.check, TextNames.ofBindings,
        name.source.typed, dynamic, TextDomain.estimate, TextEstimate.fixed, size,
        NativeText.ValueAtom.reference, ← info, ValueResult.lengthSummary, LengthSummary.ofExact, Bindings.Bound.summary]
    | true =>
      have size := BindingInfo.dynamicLength_of_fixedBounds valid.2.2 dynamic
      simp [TextTerm.check, TextNames.ofBindings,
        name.source.typed, dynamic, TextDomain.estimate, TextEstimate.dynamic, size,
        NativeText.ValueAtom.reference, ← info, ValueResult.lengthSummary, LengthSummary.ofExact, Bindings.Bound.summary]
  · exact (unionReads_empty_left _ noReads_canonical).symm

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
