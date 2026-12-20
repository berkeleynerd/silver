import Silver.IntegerLeaves713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining Compose ScalarFunctions ScalarFunctions.Initializers
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

theorem Script.simple {k rows t} (s : Script k rows t) {i n : Nat} {w : String}
    (slot : (tokens k)[i]? = some (ascii w)) (kind : true = (ascii w).head?.any part)
    (pattern : Predicate.IdentifierPattern (ascii w) = true)
    (next : lowercase (Cursor.byteAt t (skipAt t (cursor rows (i+1)))) = n)
    (notDot : n ≠ 46) :
    QualifiedNames.read t (cursor rows i) = ⟨skipAt t (cursor rows i), cursor rows (i+1), 0, 0⟩ := by
  obtain ⟨_, spelling⟩ := Predicate.fixedIdentifier_source (s.bound i) pattern (s.hit slot kind)
  rw [s.token slot kind] at spelling
  have pos := (Predicate.fixedAfter_fields (s.bound i) (s.hit slot kind)).1
  apply QualifiedNames.read_complete
  refine .bare (Nat.pos_of_ne_zero pos) spelling ?_
  intro dot
  have code : Cursor.byteAt t (skipAt t (cursor rows (i+1))) = 46 := dot.2.2.1
  rw [code] at next
  exact notDot next.symm

structure ValueHeader (t : Source) (rows : Rows) (s : ParserState) : Prop where
  colon : declarationColonAfter t s = cursor rows 53
  constant : declarationConstantAfter t s = 0

theorem valueHeader {k rows t} (src : Script k rows t) {s : ParserState}
    (input : s.position = cursor rows 51) : ValueHeader t rows s := by
  have colon : declarationColonAfter t s = cursor rows 53 := by
    rw [declarationColonAfter, declarationAfter, declarationFirst, input,
      src.identifier (i := 51) (w := "value") rfl (by decide) (by decide)]
    exact src.token (i := 52) (w := ":") (word := false) rfl (by decide)
  refine ⟨colon, ?_⟩
  rw [declarationConstantAfter, colon]
  exact Entry705.otherWord (src.hit (i := 53) (w := "small") (word := true) rfl (by decide))
    (by decide) (by decide) (by decide)

theorem ValueHeader.typeFirst {t rows s} (head : ValueHeader t rows s) :
    scalarDeclarationTypeFirst t s = skipAt t (cursor rows 53) := by
  simp only [scalarDeclarationTypeFirst, head.constant, head.colon, ne_eq, not_true_eq_false, ↓reduceIte]

attribute [local irreducible] scalarTypeAt scalarConstraintAt

theorem ValueHeader.integer {k rows t} (src : Script k rows t) {s : ParserState} {args}
    (head : ValueHeader t rows s) (ok : (integerHeader t s).allowed t s args = true) :
    (integerHeader t s).valueFirst = cursor rows 55 := by
  have next : lowercase (Cursor.byteAt t (skipAt t (cursor rows 54))) = 58 :=
    src.head (i := 54) (w := ":=") (word := false) rfl (by decide) (by decide)
  have ref := src.simple (i := 53) (w := "small") rfl (by decide) (by decide) next (by decide)
  have endpoint := (scalarTypeAt_after t s (scalarDeclarationTypeFirst t s)).resolve_left
    (IntegerHeader.prefix ok).2.1
  have fixed : (scalarTypeAt t s (scalarDeclarationTypeFirst t s)).after = cursor rows 54 := by
    rw [endpoint, head.typeFirst, show skipAt = QualifiedNames.skip from rfl, QualifiedNames.read_skipped, ref]
  have noRange : fixedAfter t (cursor rows 54) "range" true = 0 := keyword next (by decide) (by decide)
  have noConstraint (b : Integer.Interval) :
      (scalarConstraintAt t (cursor rows 54) s.scalarNames b s.arrayNames.table).after = cursor rows 54 := by
    unfold scalarConstraintAt
    simp only [noRange, ↓reduceIte]
  dsimp only [integerHeader]
  rw [fixed, noConstraint]
  exact src.token (i := 54) (w := ":=") (word := false) rfl (by decide)

theorem ValueHeader.noArray {k rows t} (src : Script k rows t) {s : ParserState}
    (head : ValueHeader t rows s) (empty : s.arrayNames.types = []) :
    let p := arrayDeclarationParts t s
    p.arrayAfter = 0 ∧ p.typeId = 0 := by
  have keyword : fixedAfter t (cursor rows 53) "array" true = 0 :=
    Entry705.otherWord (src.hit (i := 53) (w := "small") (word := true) rfl (by decide))
      (by decide) (by decide) (by decide)
  have emptyLookup (first after : Nat) : ArrayBindings.lookupType t s.arrayNames.types first after = 0 := by
    simp only [empty, ArrayBindings.lookupType, List.length_nil, ArrayBindings.lookupTypeFrom]
  have absent (p : Nat) : arrayTypeAt t s p = 0 := by simp only [arrayTypeAt, emptyLookup, ite_self]
  dsimp only [arrayDeclarationParts]
  simp only [head.constant, head.colon, keyword, ne_eq, not_true_eq_false, ↓reduceIte, absent, and_self]

theorem ValueHeader.noText {k rows t} (src : Script k rows t) {s : ParserState}
    (head : ValueHeader t rows s) (kind : TextKind) : kind.valueFirst t s = 0 := by
  have small := src.hit (i := 53) (w := "small") (word := true) rfl (by decide)
  apply Decidable.byContradiction
  intro start
  cases kind with
  | character =>
    have required : fixedAfter t (scalarDeclarationTypeFirst t s) "character" true ≠ 0 :=
      fixedAfter_nonzero start
    rw [head.typeFirst, Predicate.fixedAfter_skipped (src.bound 53)] at required
    exact required (Entry705.otherWord small (by decide) (by decide) (by decide))
  | string =>
    have required : fixedAfter t (if declarationConstantAfter t s ≠ 0 then declarationConstantAfter t s
        else declarationColonAfter t s) "string" true ≠ 0 := fixedAfter_nonzero start
    simp only [head.constant, head.colon, ne_eq, not_true_eq_false, ↓reduceIte] at required
    exact (by decide : ("small".toList[1]).toNat ≠ ("string".toList[1]).toNat)
      (Entry705.agree (t := t) (p := cursor rows 53) (s := "small") (v := "string")
        small required 1 (by decide) (by decide))

theorem checkedOriginal {text : Source} {g : Grammar text IntegerOperand} {caller bodies position flow r}
    (read : checkInteger g caller bodies position flow = some r) : g.read position = some r.original := by
  obtain ⟨v, parsed, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, outcome⟩ := Option.bind_eq_some_iff.mp rest
  cases outcome
  exact parsed

theorem valueRead {file : OriginalFile} {k rows} (src : Script k rows file.prefixBytes)
    (ctx scope state facts head) :
    (IntegerHeader.grammar head state (storedReaders file ctx scope state facts).integers).read
      (cursor rows 55) = some (decimal (cursor rows 56) 49) := by
  have semi : lowercase (Cursor.byteAt file.prefixBytes (ScalarExpression.skip file.prefixBytes (cursor rows 56))) = 59 :=
    src.head (i := 56) (w := ";") (word := false) rfl (by decide) (by decide)
  have digit := digitToken (n := 49) (src.bound 55)
    (src.token (i := 55) (w := "1") (word := true) rfl (by decide))
    (Nat.succ_ne_zero _) (by decide) rfl (by decide) (by decide) semi (by unfold EndCode; decide)
  let c := initializationContext state head.name.first head.name.after
  have visible : c.maskFirst = 0 ∨ c.maskFirst < c.maskAfter := by
    dsimp only [c, initializationContext]
    split <;> simp_all only [or_true, true_or] <;> omega
  apply (Grammar.recognizes _ (src.bound 55)).mpr
  dsimp only [IntegerHeader.grammar, storedReaders, reachedSource, reachedDepth, reachedLevel]
  exact digit.integer visible _ _ _ _ (stopped semi (by unfold EndCode; decide))

attribute [local irreducible] storedReaders readIntegerDeclaration readArrayDeclaration readBooleanDeclaration readTextObject

theorem valueAfter {file : OriginalFile} {k rows} (src : Script k rows file.prefixBytes)
    {state args before ctx scope object} (entry : state.position = cursor rows 51)
    (types : state.arrayNames.types = [])
    (read : StoredObject.ReadBy file args state before ctx scope (storedReaders file ctx scope state before) object) :
    (object.control file state (scope.caller ctx before)).position = cursor rows 57 := by
  have head := valueHeader src entry
  cases object with
  | integer r =>
    have value := readIntegerDeclaration_iff.mp read
    have allowed := value.visible
    rw [value.header] at allowed
    have atRhs := checkedOriginal value.check
    rw [value.header, ValueHeader.integer src head allowed, valueRead src] at atRhs
    change r.following = cursor rows 57
    rw [value.semicolon, ← Option.some.inj atRhs]
    exact src.token (i := 56) (w := ";") (word := false) rfl (by decide)
  | array => exact False.elim ((arrayGuards read).2 (ValueHeader.noArray src head types))
  | boolean =>
    have required : fixedAfter file.prefixBytes (scalarDeclarationTypeFirst file.prefixBytes state)
        "boolean" true ≠ 0 := (booleanGuards (readBooleanDeclaration_iff.mp read).ready).2
    rw [head.typeFirst, Predicate.fixedAfter_skipped (src.bound 53)] at required
    exact False.elim (required (Entry705.otherWord
      (src.hit (i := 53) (w := "small") (word := true) rfl (by decide)) (by decide) (by decide) (by decide)))
  | text kind r =>
    have original := (readTextObject_iff.mp read).parsed
    have start := (textGrammar_original (kind.valueFirst_bound file.prefixBytes state) original).source.start
    exact False.elim (start (ValueHeader.noText src head kind))

end Silver.Dispatch713
