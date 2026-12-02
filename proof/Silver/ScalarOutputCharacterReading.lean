module

public import Silver.ScalarOutputCharacterAtom
public import Silver.ScalarOutputNativeReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Compose Initializers Predicate ScalarReadEffects NativeText
open ScalarExpression (SymbolAt)

private theorem character_literal {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (quoted : characterLiteralAfter text (skipAt text p) ≠ 0) :
    ∃ v, OriginalLeaf origin.names g origin bodies flow .character p v
      (CharacterAtom.simple (characterLiteralAfter text (skipAt text p)) false) := by
  let byte := Cursor.byteAt text (skipAt text p + 1)
  let after := characterLiteralAfter text (skipAt text p)
  have printable := (characterLiteral_sound quoted).printable
  refine ⟨(TextReading.literal [byte]).parsed after, ?_, rfl, ?_, ?_, ⟨rfl, rfl⟩⟩
  · change ∃ h, characterHead text origin.names p = some h ∧ h.At g _
    rw [characterHead, dite_eq_left quoted]
    exact ⟨_, rfl, rfl⟩
  · exact (unionReads_empty_left _ noReads_canonical).symm
  · intro checker _
    change ((TextTerm.literal [byte]).check (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow).map TextEstimate.length = _
    have size : 1 ≤ maxSourceLength := by decide
    simp [TextTerm.check, byte, printable, size, TextEstimate.fixed, StringObjectBounds.Bounds.canonical_length,
      LengthSummary.ofExact, Bindings.Bound.summary, CharacterAtom.simple, characterValue, ValueResult.lengthSummary]

private theorem character_name {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (names : NamesBoundsValid origin.names.names)
    (noQuote : characterLiteralAfter text (skipAt text p) = 0)
    (named : let h := IndexedAtom.headAt text origin.names p
      h.target ≠ 0 ∧ h.info.isCharacter = true ∧ ScalarExpression.lookup text origin.names.scalarNames h.first h.after = 0) :
    let h := IndexedAtom.headAt text origin.names p
    ∃ v, OriginalLeaf origin.names g origin bodies flow .character p v (CharacterAtom.simple h.after true h.target) := by
  obtain ⟨name, found, after, _, info⟩ := resolved_name named.1 named.2.2
  have typed : name.info.isCharacter = true := info ▸ named.2.1
  have valid := names _ _ name.source.typed
  have fixed := fixedBoundsValid_character (typed ▸ valid.2.2)
  have size := (BindingInfo.boundsValid_length valid fixed.1).trans fixed.2.1
  refine ⟨(TextReading.reference name.target).parsed name.after, ?_, after.symm, ?_, ?_, ⟨rfl, rfl⟩⟩
  · change ∃ h, characterHead text origin.names p = some h ∧ h.At g _
    simp only [characterHead, noQuote, ne_self_iff_false, ↓reduceDIte, found, Bind.bind, Option.bind, dite_eq_left typed]
    exact ⟨_, rfl, rfl⟩
  · exact (unionReads_empty_left _ noReads_canonical).symm
  · intro checker _
    change ((TextTerm.reference name.target).check (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow).map TextEstimate.length = _
    simp [TextTerm.check, TextNames.ofBindings, name.source.typed, fixed.1, TextDomain.estimate,
      TextEstimate.fixed, size, LengthSummary.ofExact, Bindings.Bound.summary, CharacterAtom.simple, characterValue, ValueResult.lengthSummary]

private theorem character_leaf {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (bound : p ≤ text.length + 1)
    (names : NamesBoundsValid origin.names.names)
    (positive : (CharacterAtom.leaf text origin.names (fun i => integerResult origin bodies flow (g.read i)) p).after ≠ 0) :
    ∃ v, OriginalLeaf origin.names g origin bodies flow .character p v
      (CharacterAtom.leaf text origin.names (fun i => integerResult origin bodies flow (g.read i)) p) := by
  unfold CharacterAtom.leaf at positive ⊢
  dsimp only at positive ⊢
  split
  · exact character_literal origin g bodies flow p (by assumption)
  · rename_i noQuote
    split
    · exact character_name origin g bodies flow p names (Classical.not_not.mp noQuote) (by assumption)
    · rename_i noName
      exact element_leaf origin g bodies flow p bound (Classical.not_not.mp noQuote)
        (by simpa only [ite_eq_right noQuote, ite_eq_right noName] using positive)

/-- Original Character expressions use a single leaf or any number of
parentheses. Every subscript call retains its own source position. -/
structure CharacterReading {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (v : Parsed TextReading) (atom : Atom) : Prop where
  source : (textGrammar origin.names g .character).At p v
  cursor : atom.after = v.after
  mask : atom.reads = textReads origin v
  inferred : v.value.term.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names)
    (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow = some atom.toValueResult.lengthSummary

private theorem character_group {text : Source} {ctx : ParseContext} {g : Grammar text IntegerOperand} {p opened inner after}
    (bound : p ≤ text.length + 1) (opening : SymbolAt text p 40 opened)
    (parsed : (textGrammar ctx g .character).At opened inner) (closing : SymbolAt text inner.after 41 after) :
    (textGrammar ctx g .character).At p (inner.unary id after) := by
  have inside := (symbol_extent bound opening).2
  obtain ⟨n, body⟩ := (textGrammar_iff inside).mp (((textGrammar ctx g .character).recognizes inside).mpr parsed)
  exact ((textGrammar ctx g .character).recognizes bound).mp ((textGrammar_iff bound).mpr
    ⟨n + 1, GroupAt.grouped opening body closing⟩)

attribute [local irreducible] CharacterAtom.leaf IndexedAtom.read checkAt integerResult

theorem read_character_original {file : OriginalFile} (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) (names : NamesBoundsValid origin.names.names)
    (integers : g.Original (callerAt origin.names) ExpressionActual.integer) (p : Nat)
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (positive : (CharacterAtom.read file.prefixBytes origin.names (fun i => integerResult origin bodies flow (g.read i)) p).after ≠ 0) :
    ∃ v, CharacterReading origin g bodies flow p v
      (CharacterAtom.read file.prefixBytes origin.names (fun i => integerResult origin bodies flow (g.read i)) p) := by
  let text := file.prefixBytes
  let integer := fun i => integerResult origin bodies flow (g.read i)
  let opened := fixedAfter text p "(" false
  rw [CharacterAtom.read_step _ _ _ _ bound] at positive ⊢
  by_cases entered : opened ≠ 0
  · rw [ite_eq_left entered] at positive ⊢
    let inner := CharacterAtom.read text origin.names integer opened
    let closed := fixedAfter text inner.after ")" false
    have ok : closed ≠ 0 := positive
    have within : inner.after ≠ 0 := fixedAfter_nonzero ok
    have first : SymbolAt text p 40 opened := symbol_of_fixed (by decide) (by decide) bound rfl entered
    have edge := symbol_extent bound first
    obtain ⟨v, read⟩ := read_character_original origin g bodies flow names integers opened (by omega) edge.2 within
    have last : SymbolAt text v.after 41 closed := symbol_of_fixed (word := ")") (by decide) (by decide) ((textGrammar _ _ _).bounds edge.2 read.source).2
      (by rw [← read.cursor]) ok
    refine ⟨v.unary id closed, character_group bound first read.source last, rfl, ?_, read.inferred⟩
    change (if closed = 0 then noReads else inner.reads) = textReads origin (v.unary id closed)
    rw [ite_eq_right ok]
    exact read.mask
  · rw [ite_eq_right entered] at positive ⊢
    obtain ⟨v, leaf⟩ := character_leaf origin g bodies flow p bound names positive
    have closed := no_symbol_of_fixed (byte := 40) (by decide) (by decide) (Classical.not_not.mp entered)
    have source : (textGrammar origin.names g .character).At p v :=
      ((textGrammar _ _ _).recognizes bound).mp ((textGrammar_iff bound).mpr ⟨1, GroupAt.atom closed leaf.source⟩)
    exact ⟨v, source, leaf.cursor, leaf.mask, leaf.length _ (component_checks bodies flow integers start bound source)⟩
termination_by file.prefixBytes.length + 1 - p
decreasing_by
  change file.prefixBytes.length + 1 - fixedAfter file.prefixBytes p "(" false < file.prefixBytes.length + 1 - p
  have _adv := Expressions.model_fixed_advances file.prefixBytes p "(" false bound (by decide) entered
  have _last := fixedAfter_result_bound file.prefixBytes p "(" false (by decide)
  omega

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
