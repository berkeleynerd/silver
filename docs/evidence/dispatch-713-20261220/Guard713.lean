import Silver.FormalUse713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining Compose ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed Predicate

/-- The guard starts with the installed scalar name. All earlier tests in
    the length/operand classifier must defer to that lookup. -/
theorem FormalUse.integerKind {file : OriginalFile} {ctx p q n}
    (u : FormalUse file.prefixBytes ctx p q n) (cat : Visibility.Catalog) :
    relationKind file ctx cat ⟨0, 0⟩ p = .integer := by
  let t := file.prefixBytes
  have word := u.id
  have code := u.start.1
  have noLength : (lengthAt file.prefixBytes ctx p false).after = 0 := by
    simp only [lengthAt, u.endpoint, u.target, Nat.one_ne_zero, Bool.false_and,
      Bool.false_eq_true, ne_eq, not_false_eq_true, or_true, ↓reduceIte]
  have noOp : ScalarExpression.symbol t p 40 = 0 :=
    ScalarExpression.Precedence.symbol_absent.mpr (u.start.noOpen (by omega))
  have classed : classificationStart file.prefixBytes p = some (skipAt file.prefixBytes p) :=
    ite_eq_left noOp
  have noNot : fixedAfter file.prefixBytes (skipAt file.prefixBytes p) "not" true = 0 :=
    keyword u.start.stable.1 (by decide) (by change n ≠ 110; omega)
  have isName : nameKind file ctx cat ⟨0,0⟩ (skipAt file.prefixBytes p) = .integer := by
    dsimp only [nameKind]
    rw [show skipAt = QualifiedNames.skip from rfl, QualifiedNames.read_skipped, u.ref]
    simp only [u.target, u.positive, Nat.one_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte]
  have good : ¬(skipAt file.prefixBytes p = 0 ∨ skipAt file.prefixBytes p > file.prefixBytes.length) :=
    not_or.mpr ⟨u.start.2.1, Nat.not_lt_of_ge u.start.2.2⟩
  have letter : 64 < Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) := by
    change 64 < Cursor.byteAt file.prefixBytes (ScalarExpression.skip file.prefixBytes p)
    unfold lowercase at code
    split at code <;> omega
  simp only [relationKind, noLength, ne_eq, not_true_eq_false, ↓reduceIte, operandKind,
    classed, good, noNot, isName]
  split <;> first | omega | split <;> first | omega | split <;> first | omega | rfl

theorem lessThan {k rows t} (src : Script k rows t) :
    (comparisons t).At (cursor rows 34) (cursor rows 35) .lt := by
  have lt : fixedAfter t (cursor rows 34) "<" false = cursor rows 35 :=
    src.token (i := 34) (w := "<") (word := false) rfl (by decide)
  have hit := src.hit (i := 34) (w := "<") (word := false) rfl (by decide)
  have code : lowercase (Cursor.byteAt t (ScalarExpression.skip t (cursor rows 34))) = 60 :=
    Installation.leading hit (by decide)
  have next : lowercase (Cursor.byteAt t (ScalarExpression.skip t (cursor rows 35))) = 57 :=
    src.head (i := 35) (w := "9") (word := true) rfl (by decide) (by decide)
  have notLe : fixedAfter t (cursor rows 34) "<=" false = 0 := by
    apply Decidable.byContradiction
    intro both
    have matched := (fixedAfter_fields (src.bound 34) both).2.2.1
    simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at matched
    have eq : lowercase (Cursor.byteAt t (skipAt t (cursor rows 34)+1)) = 61 :=
      matched.1.2 ⟨1, by decide⟩
    have whereAt : cursor rows 35 = skipAt t (cursor rows 34)+1 :=
      lt.symm.trans (fixedAfter_fields (src.bound 34) hit).2.2.2
    rw [← whereAt] at eq
    have direct := Predicate.lowercase_symbol (by decide : Named.letter 61 = false) eq
    rw [ScalarExpression.skip, ite_eq_right (show cursor rows 35 ≠ 0 from Nat.succ_ne_zero _),
      Cursor.triviaPosition_equation _ _ (cursor_positive rows 35) (src.bound _)] at next
    simp [direct, whitespace, lowercase] at next
  have a : fixedAfter t (cursor rows 34) "/=" false = 0 := keyword code (by decide) (by decide)
  have b : fixedAfter t (cursor rows 34) ">=" false = 0 := keyword code (by decide) (by decide)
  have c : fixedAfter t (cursor rows 34) "=" false = 0 := keyword code (by decide) (by decide)
  apply ((comparisons t).recognizes (src.bound 34)).mp
  rw [comparisons_eq]
  simp [Predicate.comparisonAt, a, b, c, notLe, lt, show cursor rows 35 ≠ 0 from Nat.succ_ne_zero _]

theorem noLogic {k rows t} (src : Script k rows t) :
    ¬ ∃ after op, (logical t).At (cursor rows 36) after op := by
  have code : lowercase (Cursor.byteAt t (ScalarExpression.skip t (cursor rows 36))) = 116 :=
    src.head (i := 36) (w := "then") (word := true) rfl (by decide) (by decide)
  have a : fixedAfter t (cursor rows 36) "and" true = 0 := keyword code (by decide) (by decide)
  have b : fixedAfter t (cursor rows 36) "or" true = 0 := keyword code (by decide) (by decide)
  have c : fixedAfter t (cursor rows 36) "xor" true = 0 := keyword code (by decide) (by decide)
  apply ((logical t).absent_iff (src.bound 36)).mp
  rw [logical_eq]
  simp [chainOperator, a, b, c]

theorem guardName {file : OriginalFile} {k rows ctx f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (body : BodyContext f bounds ctx) :
    FormalUse file.prefixBytes ctx (cursor rows 33) (cursor rows 34) (initialLetter k) :=
  formalUse (i := 33) (n := 60) src mark body rfl
    (src.head (i := 34) (w := "<") (word := false) rfl (by decide) (by decide)) (by decide)

/-- A successful scalar relation reading is deterministic before the
    two branch flows are computed. No truth value is assumed. -/
theorem relationEnd {file : OriginalFile} {k rows ctx f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (body : BodyContext f bounds ctx)
    (cat : Visibility.Catalog) (r : Readers file.prefixBytes) {v}
    (parsed : (relations (countedInteger (integerLevel file ctx cat ⟨0,0⟩ ctx.scalarNames r .allElements))
      integerRelation).At (cursor rows 33) v) : v.after = cursor rows 36 := by
  let g := countedInteger (integerLevel file ctx cat ⟨0,0⟩ ctx.scalarNames r .allElements)
  have lt : Ends file.prefixBytes (cursor rows 34) := stopped
    (n := 60) (src.head (i := 34) (w := "<") (word := false) rfl (by decide) (by decide))
    (by unfold EndCode; decide)
  have first : g.At (cursor rows 33) (variableAt (cursor rows 34)) :=
    ⟨⟨_, (guardName src mark body).signed cat r .allElements (lt _), .stop (lt _)⟩,
      (by decide : 1 + 0 ≤ ScalarExpression.maxOperands)⟩
  have next : lowercase (Cursor.byteAt file.prefixBytes (ScalarExpression.skip file.prefixBytes (cursor rows 36))) = 116 :=
    src.head (i := 36) (w := "then") (word := true) rfl (by decide) (by decide)
  have digit := digitToken (n := 57) (src.bound 35)
    (src.token (i := 35) (w := "9") (word := true) rfl (by decide))
    (Nat.succ_ne_zero _) (by decide) rfl (by decide) (by decide) next (by unfold EndCode; decide)
  have last : g.At (cursor rows 35) (decimal (cursor rows 36) 57) :=
    digit.integer (.inl body.mask) cat _ r _ (stopped next (by unfold EndCode; decide))
  have result : (relations g integerRelation).At (cursor rows 33)
      ((variableAt (cursor rows 34)).binary (BooleanOperand.scalarCompare .lt) (decimal (cursor rows 36) 57)) :=
    RelationAt.compared first (lessThan src) rfl last
  have uniq := (relations g integerRelation).recognizes (v := v) (src.bound 33)
  have eq := Option.some.inj ((uniq.mpr parsed).symm.trans (((relations g integerRelation).recognizes
    (src.bound 33)).mpr result))
  exact congrArg (fun r : Mixed.Parsed BooleanOperand => r.after) eq

theorem guardEnd {file : OriginalFile} {k rows ctx f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (body : BodyContext f bounds ctx)
    (cat model bodies lengths facts) {v}
    (read : ((reachedSource file ctx cat ⟨0,0⟩ model bodies lengths).condition .allElements).read facts
      (cursor rows 33) = some v) : v.original.after = cursor rows 36 := by
  have parsed := (ConditionGrammar.recognizes _ (src.bound 33)).mp read
  dsimp only [reachedSource, reachedDepth, reachedLevel] at parsed
  obtain ⟨head, first, tail⟩ := parsed
  have endpoint : head.original.after = cursor rows 36 := by
    dsimp only [ConditionGrammar.selected] at first
    rw [(guardName src mark body).integerKind cat] at first
    exact relationEnd src mark body cat _ first.1
  cases tail with
  | stop => exact endpoint
  | next token =>
    rw [endpoint] at token
    exact False.elim (noLogic src ⟨_, _, token⟩)

open ControlNative ControlNative.Ordinary ApplicationPackages in
theorem positiveAt {file : OriginalFile} {k rows f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) {scope : ControlNative.Ordinary.Scope}
    (body : BodyContext f bounds scope.ctx) (original : scope.text = file.prefixBytes)
    (p : OriginalBody file) (run : BodyReader) (before : ApplicationScan)
    (entry : before.scan.position = cursor rows 32)
    (good : (arm (p.recursive run) scope before "if").positive.scan.position ≠ 0) :
    (arm (p.recursive run) scope before "if").positive.scan.position = cursor rows 37 := by
  let a := arm (p.recursive run) scope before "if"
  let g := (reachedSource file scope.ctx scope.catalog ⟨0,0⟩ scope.ctx.flow
    (p.sources.bodies scope.catalog) (p.sources.lengths [] scope.ctx)).condition .allElements
  have tested : a.tested.scan.position = cursor rows 33 := by
    change fixedAfter scope.text before.scan.position "if" true = _
    rw [original, entry]
    exact src.token (i := 32) (w := "if") (word := true) rfl (by decide)
  have raw : a.condition = Guard.projected scope.ctx scope.catalog g a.tested := Guard.native_projection ..
  change fixedAfter scope.text a.condition.1.after "then" true ≠ 0 at good
  change fixedAfter scope.text a.condition.1.after "then" true = _
  cases read : g.read a.tested.scan.facts a.tested.scan.position with
  | none =>
    simp only [Guard.projected, read] at raw
    rw [raw] at good
    exact False.elim (good rfl)
  | some v =>
    simp only [Guard.projected, read] at raw
    rw [tested] at read
    have pos := guardEnd src mark body scope.catalog scope.ctx.flow
      (p.sources.bodies scope.catalog) (p.sources.lengths [] scope.ctx) a.tested.scan.facts read
    rw [original, raw]
    change fixedAfter file.prefixBytes v.original.after "then" true = _
    rw [pos]
    exact src.token (i := 36) (w := "then") (word := true) rfl (by decide)

end Silver.Dispatch713
