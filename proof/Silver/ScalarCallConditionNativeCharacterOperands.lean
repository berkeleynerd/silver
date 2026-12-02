module

public import Silver.ScalarCallConditionNativeTextBudget

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate ScalarExpression.Native
open NativeText (Atom)
open ScalarExpression (SymbolAt)

/-- These fields distinguish a named or indexed Character from a literal
when a comparison decides whether it has at least one nonliteral operand. -/
structure CharacterFields (after : Nat) (term : TextTerm) (value : Atom) : Prop where
  cursor : value.after = after
  nonliteral : value.nonliteralSeen = term.nonliteral
  operands : value.operands = textOperandCount term

private theorem no_open {text : Source} {p : Nat} (bound : p ≤ text.length + 1)
    (byte : Cursor.byteAt text (skipAt text p) ≠ 40) : fixedAfter text p "(" false = 0 := by
  apply Classical.byContradiction
  intro opening
  have symbol : SymbolAt text p 40 _ := OutputStatement.symbol_of_fixed (by decide) (by decide) bound rfl opening
  exact byte symbol.2.2.1

private theorem name_tokens {text : Source} {ctx : ParseContext} {p after target info}
    (bound : p ≤ text.length + 1) (name : TextNameAt text ctx p after target info) :
    fixedAfter text p "(" false = 0 ∧ characterLiteralAfter text (skipAt text p) = 0 := by
  obtain ⟨_, spelling⟩ := name.spelling
  have letter : Named.letter (Cursor.byteAt text (skipAt text p)) = true := by
    cases spelling; assumption
  simp only [Named.letter, decide_eq_true_eq] at letter
  refine ⟨no_open bound (by omega), ?_⟩
  apply Classical.byContradiction
  intro quoted
  have first := (characterLiteral_sound quoted).opening
  omega

private theorem character_literal_fields {text : Source} {ctx : ParseContext} (integer : Nat → FullResult)
    {p byte after} (bound : p ≤ text.length + 1) (literal : CharacterLiteralAt text (skipAt text p) byte after) :
    CharacterFields after (.literal [byte]) (NativeText.CharacterAtom.read text ctx integer p) := by
  have closed := no_open bound (show Cursor.byteAt text (skipAt text p) ≠ 40 by rw [literal.opening]; decide)
  have present : after ≠ 0 := by rw [literal.following]; omega
  rw [NativeText.CharacterAtom.read_step _ _ _ _ bound, ite_eq_right (by simp [closed])]
  simp only [NativeText.CharacterAtom.leaf, NativeText.IndexedAtom.headAt, characterLiteral_complete literal, ite_eq_left present]
  exact ⟨rfl, rfl, rfl⟩

private theorem character_name_fields {text : Source} {ctx : ParseContext} (integer : Nat → FullResult)
    {p after target info} (bound : p ≤ text.length + 1) (name : TextNameAt text ctx p after target info)
    (typed : info.isCharacter = true) :
    CharacterFields after (.reference target) (NativeText.CharacterAtom.read text ctx integer p) := by
  let h := NativeText.IndexedAtom.headAt text ctx p
  obtain ⟨stop, id, row⟩ := OutputStatement.resolved_fields (⟨after, target, info, name⟩ : ResolvedTextName text ctx p)
  have endName : h.after = after := stop.symm
  have selected : h.target ≠ 0 ∧ h.info.isCharacter = true ∧ ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0 :=
    ⟨id ▸ name.positive, row ▸ typed, endName ▸ name.unmasked⟩
  obtain ⟨closed, unquoted⟩ := name_tokens bound name
  rw [NativeText.CharacterAtom.read_step _ _ _ _ bound, ite_eq_right (by simp [closed])]
  change CharacterFields after _ (if characterLiteralAfter text h.first ≠ 0 then _ else if _ then _ else _)
  rw [ite_eq_right (show ¬ characterLiteralAfter text h.first ≠ 0 from fun positive => positive unquoted), ite_eq_left selected]
  exact ⟨endName, rfl, rfl⟩

theorem character_element_route {text : Source} {ctx : ParseContext} (integer : Nat → FullResult)
    {p after target info} (bound : p ≤ text.length + 1) (name : TextNameAt text ctx p after target info)
    (string : info.isCharacter = false) :
    NativeText.CharacterAtom.read text ctx integer p = NativeText.IndexedAtom.read text ctx p true integer := by
  let h := NativeText.IndexedAtom.headAt text ctx p
  obtain ⟨_, _, row⟩ := OutputStatement.resolved_fields (⟨after, target, info, name⟩ : ResolvedTextName text ctx p)
  obtain ⟨closed, unquoted⟩ := name_tokens bound name
  have noName : ¬(h.target ≠ 0 ∧ h.info.isCharacter = true ∧ ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0) := by
    intro selected
    have impossible := (congrArg Bindings.BindingInfo.isCharacter (show info = h.info from row)).trans selected.2.1
    simp only [string, Bool.false_eq_true] at impossible
  rw [NativeText.CharacterAtom.read_step _ _ _ _ bound, ite_eq_right (by simp [closed])]
  change (if characterLiteralAfter text h.first ≠ 0 then _ else if _ then _ else _) = _
  rw [ite_eq_right (show ¬ characterLiteralAfter text h.first ≠ 0 from fun positive => positive unquoted), ite_eq_right noName]

private theorem element_fields {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (checker : Checker) {p nameAfter start after target info}
    {v : Parsed IntegerOperand} (bound : p ≤ text.length + 1)
    (name : TextNameAt text origin.names p nameAfter target info) (string : info.isCharacter = false)
    (fixed : info.dynamic = false) (opening : SymbolAt text nameAfter 40 start)
    (mark : GroupScan.contains text start .indexRange = false) (source : g.At start v)
    (closing : SymbolAt text v.after 41 after)
    (count : textOperandCount (.characterAt target v.value.term) ≤ maxExpressionOperands)
    (agree : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow =
      v.value.term.infer checker flow) {length : LengthSummary}
    (checked : (TextTerm.characterAt target v.value.term).inferLength (TextNames.ofBindings origin.names.names)
      (callerAt origin.names) checker flow = some length) :
    let integer := fun q => integerResult origin bodies flow (g.read q)
    CharacterFields after (.characterAt target v.value.term) (NativeText.CharacterAtom.read text origin.names integer p) := by
  let integer := fun q => integerResult origin bodies flow (g.read q)
  change CharacterFields after (.characterAt target v.value.term) (NativeText.CharacterAtom.read text origin.names integer p)
  have nameEnd := name.extent bound
  have opened := symbol_extent nameEnd.2 opening
  have sub := g.bounds opened.2 source
  have last := symbol_extent sub.2 closing
  have base : (TextNames.ofBindings origin.names.names).fixed target = some (BindingInfo.objectBounds info) := by
    simp [TextNames.fixed, TextNames.ofBindings, name.typed, fixed]
  simp only [TextTerm.inferLength, TextTerm.check, base, Option.bind_eq_bind, Option.bind_some] at checked
  obtain ⟨_, evaluated, _⟩ := Option.map_eq_some_iff.mp checked
  obtain ⟨indices, captured, good⟩ := Option.bind_eq_some_iff.mp evaluated
  obtain ⟨b, inferred, fits⟩ := Option.bind_eq_some_iff.mp captured
  split at fits
  · rename_i inside
    cases fits
    have nonempty : indices.isEmpty = false := by
      have both : (!indices.isEmpty && indices.included .full) = true := inside
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
      exact both.1
    have indexOk : StringIndexing.indexCheck info.firstIndex (BindingInfo.objectBounds info).length indices = true := by
      split at good <;> first | assumption | contradiction
    have counted : v.value.term.readCount < maxExpressionOperands := by change _ + 1 ≤ _ at count; omega
    have raw := integerResult_read origin bodies flow v indices (by omega) (Nat.le_of_lt counted) (agree.trans inferred)
    rw [← (g.recognizes opened.2).mpr source] at raw
    have done : (integer start).after = v.after := congrArg (fun x : FullResult => x.after) raw
    have cell : (integer start).bounds = indices := congrArg (fun x : FullResult => x.bounds) raw
    have leaves : (integer start).operands = v.value.term.readCount := congrArg (fun x : FullResult => x.operands) raw
    have limit : NativeText.IndexedAtom.rejectsElement p after info (integer start) = false := by
      simp only [NativeText.IndexedAtom.rejectsElement, cell, leaves, decide_eq_false_iff_not]
      have range : indices.lower ≤ indices.upper ∧ info.firstIndex ≤ indices.lower ∧
          indices.upper < info.firstIndex + ((BindingInfo.objectBounds info).length : Int) := of_decide_eq_true indexOk
      obtain ⟨nonemptyIndex, lower, upper⟩ := range
      simp only [BindingInfo.objectBounds, StringObjectBounds.Bounds.length] at upper
      omega
    have indexed := NativeText.IndexedAtom.element_at integer name fixed string opening (by omega) mark
      (show (integer start).after ≠ 0 by rw [done]; omega) (cell ▸ nonempty) (done ▸ closing) limit
    rw [character_element_route integer bound name string, indexed]
    exact ⟨rfl, rfl, congrArg (· + 1) leaves⟩
  · contradiction

private theorem character_syntax {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (checker : Checker) {kind p after t}
    (source : TextSyntax text origin.names g kind p after t) (character : kind = .character)
    (bound : p ≤ text.length + 1) (count : textOperandCount t.term ≤ maxExpressionOperands)
    (agreement : OutputStatement.ComponentChecks origin.names bodies flow t.components checker) {length : LengthSummary}
    (checked : t.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow = some length) :
    let integer := fun q => integerResult origin bodies flow (g.read q)
    CharacterFields after t.term (NativeText.CharacterAtom.read text origin.names integer p) := by
  let integer := fun q => integerResult origin bodies flow (g.read q)
  induction source with
  | stringLiteral | stringName | image | slice | concatenate => cases character
  | characterLiteral literal => exact character_literal_fields integer bound literal
  | characterName name typed => exact character_name_fields integer bound name typed
  | @element p nameAfter start after target info v name string fixed opening mark value closing =>
    exact element_fields origin g bodies flow checker bound name string fixed opening mark value closing count
      (agreement ⟨start, v⟩ List.mem_cons_self) checked
  | @grouped kind p start innerAfter after t opening inner closing ih =>
    have openToken := NativeText.ImageAtom.fixed_of_symbol (word := "(") (by decide) (by decide) opening
    have began : fixedAfter text p "(" false ≠ 0 := openToken ▸ (ScalarExpression.symbolAt_iff.mp opening).2
    have edge := symbol_extent bound opening
    have inside := ih character edge.2 count agreement checked
    have closeToken := NativeText.ImageAtom.fixed_of_symbol (word := ")") (by decide) (by decide) closing
    change CharacterFields after _ (NativeText.CharacterAtom.read text origin.names integer p)
    rw [NativeText.CharacterAtom.read_step _ _ _ _ bound, ite_eq_left began, openToken]
    refine ⟨?_, inside.nonliteral, inside.operands⟩
    change fixedAfter text (NativeText.CharacterAtom.read text origin.names integer start).after ")" false = after
    rw [inside.cursor, closeToken]

/-- A checked original Character, including any grouping and a subscript
whose calls use the current Integer table, is read by Character_At with its
actual closing cursor, nonliteral flag, operand count and read effects. -/
theorem checked_character_fields {file : OriginalFile} (origin : ReadEffects.Context)
    (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (flow : Flow)
    (names : NamesBoundsValid origin.names.names) (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    {p v} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (original : (textGrammar origin.names g .character).At p v)
    (count : textOperandCount v.value.term.term ≤ maxExpressionOperands) {length : LengthSummary}
    (checked : v.value.term.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names)
      (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow = some length) :
    let native := NativeText.CharacterAtom.read file.prefixBytes origin.names (fun q => integerResult origin bodies flow (g.read q)) p
    CharacterFields v.after v.value.term.term native ∧ native.reads = OutputStatement.textReads origin v := by
  let grammar := textGrammar origin.names g .character
  have parsed := (grammar.recognizes bound).mpr original
  have syntaxAt := textGrammar_original bound parsed
  have result := character_syntax origin g bodies flow _ syntaxAt.source rfl bound count
    (OutputStatement.component_checks bodies flow integers start bound original) checked
  have advance := (grammar.bounds bound original).1
  obtain ⟨other, seen⟩ := OutputStatement.read_character_original origin g bodies flow names integers p start bound
    (result.cursor ▸ Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance))
  have unique : other = v := Option.some.inj (((grammar.recognizes bound).mpr seen.source).symm.trans parsed)
  exact ⟨result, unique ▸ seen.mask⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
