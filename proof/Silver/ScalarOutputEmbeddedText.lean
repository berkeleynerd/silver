module

public import Silver.ScalarOutputTextLeaf

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Compose Initializers Predicate ScalarReadEffects ScalarExpression.Native
open ScalarExpression (SymbolAt)

/-- The punctuation consumed by the native reader is the same single source
byte after trivia as the Integer and text grammars use. -/
theorem symbol_of_fixed {text : Source} {p after byte : Nat} {word : String}
    (spelling : word.toList.map Char.toNat = [byte]) (punctuation : byte < 65)
    (bound : p ≤ text.length + 1) (fixed : fixedAfter text p word false = after) (present : after ≠ 0) :
    SymbolAt text p byte after := by
  have one : word.toList.length = 1 := by simpa only [List.length_map, List.length_singleton] using congrArg List.length spelling
  obtain ⟨pos, fits, letters, last⟩ := (punctuation_iff (by omega)).mpr ⟨fixed, present⟩
  have skipped := Cursor.triviaPosition_bounds text p (by omega) bound
  have first := letters ⟨0, by simp only [spelling, List.length_singleton]; decide⟩
  simp only [spelling, Nat.add_zero, List.getElem_cons_zero] at first
  have raw : Cursor.byteAt text (Cursor.triviaPosition text p) = byte := by
    unfold lowercase at first; split at first <;> omega
  simp only [spelling, List.length_singleton] at fits
  simp only [SymbolAt, ScalarExpression.skip, pos, ↓reduceIte, one] at last ⊢
  exact ⟨by omega, by omega, raw, last⟩

theorem no_symbol_of_fixed {text : Source} {p byte : Nat} {word : String}
    (spelling : word.toList.map Char.toNat = [byte]) (unchanged : lowercase byte = byte)
    (missing : fixedAfter text p word false = 0) : ¬ ∃ n, SymbolAt text p byte n := by
  rintro ⟨n, token⟩
  have fixed := NativeText.ImageAtom.fixed_of_symbol spelling unchanged token
  exact (ScalarExpression.symbolAt_iff.mp token).2 (fixed.symm.trans missing)

open Integer in
theorem inferred_bounded {t : IntegerOperand} {checker flow b} (found : t.infer checker flow = some b) : b.Bounded := by
  induction t generalizing b with
  | existing e => exact e.infer_bounded found
  | indexed a i _ =>
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp found
    exact arrayReadRange_bounded read
  | call k =>
    unfold IntegerOperand.infer at found
    split at found
    · contradiction
    obtain ⟨d, _, checked⟩ := Option.bind_eq_some_iff.mp found
    cases d with
    | integer _ => exact ((accepted_iff _ _).mp checked).2 ▸ checked_bounded _
    | boolean | array => contradiction
  | unary op t ih =>
    obtain ⟨a, input, finish⟩ := Option.bind_eq_some_iff.mp found
    cases op with
    | positive | grouped => cases finish; exact ih input
    | negative => exact ((accepted_iff _ _).mp finish).2 ▸ checkedNegate_bounded _
    | absolute => exact ((accepted_iff _ _).mp finish).2 ▸ checkedAbsolute_bounded _
  | binary op l r _ _ =>
    obtain ⟨a, _, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, _, finish⟩ := Option.bind_eq_some_iff.mp rest
    rw [← ((accepted_iff _ _).mp finish).2]
    cases op with
    | add => exact checkedAdd_bounded ..
    | subtract => exact checkedSubtract_bounded ..
    | multiply => exact checkedMultiply_bounded ..
    | divide => exact checkedDivide_bounded ..
    | modulo => exact checkedModulo_bounded ..
    | remainder => exact checkedRemainder_bounded ..

/-- A positive nested Integer result identifies the original grammar reading,
its full local call table, its checked bounds and the selected read effect. -/
structure IntegerAt {text : Source} (g : Grammar text IntegerOperand) (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) (p : Nat) (v : Parsed IntegerOperand) (native : FullResult) : Prop where
  source : g.At p v
  cursor : native.after = v.after
  inferred : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow = some native.bounds
  mask : native.reads = ReadEffects.complete origin (.integer v.value.term) v.value.entries
  sourceStatic : native.isStatic = v.value.term.sourceStatic origin.names.scalarNames
  operands : native.operands = v.value.term.readCount

theorem integer_at {text : Source} (g : Grammar text IntegerOperand) (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) {p : Nat} (bound : p ≤ text.length + 1)
    (positive : (integerResult origin bodies flow (g.read p)).after ≠ 0) :
    ∃ v, IntegerAt g origin bodies flow p v (integerResult origin bodies flow (g.read p)) := by
  cases parsed : g.read p with
  | none => rw [parsed] at positive; exact False.elim (positive rfl)
  | some v =>
    rw [parsed] at positive
    by_cases rejected : v.after = 0 ∨ v.value.term.readCount > ScalarExpression.maxOperands
    · rw [integerResult, ite_eq_left rejected] at positive; exact False.elim (positive rfl)
    cases inferred : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow with
    | none => rw [integerResult, ite_eq_right rejected, inferred] at positive; exact False.elim (positive rfl)
    | some b =>
      rw [integerResult_read _ _ _ _ b (by omega) (by omega) inferred]
      exact ⟨v, (g.recognizes bound).mp parsed, rfl, inferred, rfl, rfl, rfl⟩

/-- Once the enclosing expression has been parsed, component lookup in its
ordered table agrees with lookup in each individual source operand. -/
def ComponentChecks (ctx : ParseContext) (bodies : Bodies) (flow : Flow) (cs : List (Initializers.Component IntegerOperand))
    (checker : Checker) : Prop := ∀ c ∈ cs,
  c.term.infer (checkAt (expressionActualOps (callerAt ctx)) c.parsed.value.entries bodies) flow = c.term.infer checker flow

structure OriginalLeaf {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand)
    (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow) (kind : TextKind)
    (p : Nat) (v : Parsed TextReading) (atom : NativeText.Atom) : Prop where
  source : (textAtoms text ctx g kind).At p v
  cursor : atom.after = v.after
  mask : atom.reads = textReads origin v
  length : ∀ checker, ComponentChecks ctx bodies flow v.value.term.components checker →
    v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx) checker flow = some atom.toValueResult.lengthSummary
  fields : LeafFields v atom

theorem OriginalLeaf.checked {text ctx g origin bodies flow kind p v atom} (checker : Checker)
    (h : OriginalLeaf (text := text) ctx g origin bodies flow kind p v atom)
    (checks : ComponentChecks ctx bodies flow v.value.term.components checker) :
    LeafAt ctx g origin checker flow kind p v atom := ⟨h.source, h.cursor, h.length checker checks, h.mask, h.fields⟩

theorem OriginalLeaf.of_all {text ctx g origin bodies flow kind p atom} (bound : p ≤ List.length text + 1)
    (read : ∀ checker, ∃ v, LeafAt (text := text) ctx g origin checker flow kind p v atom) :
    ∃ v, OriginalLeaf ctx g origin bodies flow kind p v atom := by
  obtain ⟨v, original⟩ := read (fun _ _ => none)
  refine ⟨v, original.source, original.cursor, original.mask, ?_, original.fields⟩
  intro checker _
  obtain ⟨w, leaf⟩ := read checker
  have eq := Option.some.inj ((((textAtoms text ctx g kind).recognizes bound).mpr leaf.source).symm.trans
    (((textAtoms text ctx g kind).recognizes bound).mpr original.source))
  exact eq ▸ leaf.length

theorem resolved_fields {text : Source} {ctx : ParseContext} {p : Nat} (name : ResolvedTextName text ctx p) :
    name.after = (NativeText.IndexedAtom.headAt text ctx p).after ∧
      name.target = (NativeText.IndexedAtom.headAt text ctx p).target ∧ name.info = (NativeText.IndexedAtom.headAt text ctx p).info := by
  obtain ⟨_, span⟩ := name.source.spelling
  have positive := (lookupName_found (name.source.selected ▸ name.source.positive)).1
  have after : nameAfter text (skipAt text p) = name.after := by simp [nameAfter, positive, Named.identifierEnd_complete span]
  simp [NativeText.IndexedAtom.headAt, after, name.source.selected, name.source.typed]

private theorem image_fallback {text ctx p}
    (noQuote : (literalAt text (skipAt text p)).after = 0)
    (noReference : ¬ ((NativeText.IndexedAtom.headAt text ctx p).target ≠ 0 ∧
      (NativeText.IndexedAtom.headAt text ctx p).info.isCharacter = false ∧
      ScalarExpression.lookup text ctx.scalarNames (skipAt text p) (nameAfter text (skipAt text p)) = 0)) :
    stringHead text ctx p = readImageHead text ctx p := by
  rw [stringHead, dite_eq_right (missing_literal noQuote)]
  cases found : resolveTextName text ctx p with
  | none => rfl
  | some name =>
    obtain ⟨after, id, info⟩ := resolved_fields name
    have skip : ¬ name.info.isCharacter = false := by
      intro str
      have endName : name.after = nameAfter text (skipAt text p) := after
      exact noReference ⟨id ▸ name.source.positive, info ▸ str, endName ▸ name.source.unmasked⟩
    exact dite_eq_right skip

private theorem imageHead_at {text ctx p start} (head : ImagePrefixAt text ctx p start) :
    readImageHead text ctx p = some (.image start head) := by
  obtain ⟨typed, names, scalars, arrays, types⟩ := head.typed
  obtain ⟨present, ordered, named, parsed⟩ := head.attributeName
  unfold readImageHead
  dsimp only
  rw [dite_eq_left ⟨head.visible, typed, names, scalars, arrays, types, present, ordered, named, parsed.symm ▸ head.advance⟩]
  cases parsed
  rfl

theorem image_leaf {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat)
    (noQuote : (literalAt text (skipAt text p)).after = 0)
    (noReference : ¬ ((NativeText.IndexedAtom.headAt text origin.names p).target ≠ 0 ∧
      (NativeText.IndexedAtom.headAt text origin.names p).info.isCharacter = false ∧
      ScalarExpression.lookup text origin.names.scalarNames (skipAt text p) (nameAfter text (skipAt text p)) = 0))
    (positive : (NativeText.ImageAtom.read text origin.names p (fun i => integerResult origin bodies flow (g.read i))).after ≠ 0) :
    ∃ v, OriginalLeaf origin.names g origin bodies flow .string p v
      (NativeText.ImageAtom.read text origin.names p (fun i => integerResult origin bodies flow (g.read i))) := by
  let h := NativeText.ImageAtom.readPrefix text p
  let integer := fun i => integerResult origin bodies flow (g.read i)
  let stop := fixedAfter text (integer h.start).after ")" false
  have ok : NativeText.ImageAtom.guards.any (NativeText.ImageAtom.Guard.test text origin.names p h) = false := by
    apply Bool.eq_false_iff.mpr
    intro failed
    rw [NativeText.ImageAtom.read, ite_eq_left failed] at positive
    exact positive rfl
  have advanced : p < stop := by
    apply Nat.lt_of_not_ge; intro failed
    rw [NativeText.ImageAtom.read, ite_eq_right (Bool.eq_false_iff.mp ok), ite_eq_left failed] at positive
    exact positive rfl
  have head := (NativeText.ImageAtom.prefix_iff text origin.names p h.start).mpr ⟨ok, rfl⟩
  have child : (integer h.start).after ≠ 0 := by
    intro bad
    have failed : stop = 0 := by simp [stop, bad, fixedAfter]
    omega
  obtain ⟨v, nested⟩ := integer_at g origin bodies flow head.bounded child
  have ended := (g.bounds head.bounded nested.source).2
  have close : SymbolAt text v.after 41 stop := symbol_of_fixed (word := ")") (by decide) (by decide) ended
    (by change fixedAfter text v.after ")" false = fixedAfter text (integer h.start).after ")" false; rw [nested.cursor]) (by omega)
  have physical := NativeText.ImageAtom.accepted head integer (show fixedAfter text (integer h.start).after ")" false = stop from rfl) advanced
  change ∃ v, OriginalLeaf _ _ _ _ _ _ _ v (NativeText.ImageAtom.read text origin.names p integer)
  rw [physical]
  let c : Initializers.Component IntegerOperand := ⟨h.start, v⟩
  refine ⟨(TextReading.image c).parsed stop, ?_, rfl, ?_, ?_, ⟨rfl, rfl⟩⟩
  · change ∃ head, stringHead text origin.names p = some head ∧ head.At g _
    exact ⟨_, (image_fallback noQuote noReference).trans (imageHead_at head), v, nested.source, stop, close, rfl⟩
  · change (integer h.start).reads = _
    rw [nested.mask]
    simp only [textReads, TextReading.parsed, TextReading.image, componentEntries, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ReadEffects.text, ReadEffects.complete, ReadEffects.actual, c, Initializers.Component.term]
  · intro checker checks
    have same := checks c List.mem_cons_self
    have inferred := same.symm.trans nested.inferred
    change (c.term.infer checker flow).map LengthSummary.ofImage = _
    rw [inferred, Option.map_some]
    exact congrArg some (NativeText.ImageAtom.finish_summary stop (integer h.start) (inferred_bounded nested.inferred)).symm

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
