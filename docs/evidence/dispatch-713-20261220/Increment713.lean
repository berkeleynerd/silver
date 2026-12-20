import Silver.Guard713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed
open ScalarExpression (skip SymbolAt)
open ScalarExpression.Precedence (AtLevel operatorAfter operatorAfter_sound)

theorem plusToken {k rows t} (src : Script k rows t) :
    (¬ ∃ a op, (integerOperators t .multiplying).At (cursor rows 41) a op) ∧
    (integerOperators t .adding).At (cursor rows 41) (cursor rows 42) .add := by
  obtain ⟨positive, inside, plus, last⟩ := src.symbolAt (i := 41) (w := "+") (code := 43)
    rfl (by decide) (by decide) rfl (by decide)
  have op : operatorAfter t (skip t (cursor rows 41)) .adding = cursor rows 42 := by
    rw [last]
    simp [operatorAfter, AtLevel, ScalarExpression.binaryAfter, plus, positive, Nat.not_lt_of_ge inside]
  have present : operatorAfter t (skip t (cursor rows 41)) .adding ≠ 0 := by
    rw [op]; exact Nat.succ_ne_zero _
  refine ⟨?_, op ▸ operatorAfter_sound present, ?_⟩
  · rintro ⟨_, _, tok, _⟩
    exact tok.precedence.1 (.inl plus)
  · rw [integerOperator, plus]; rfl

def sumAt (rows : Rows) : Mixed.Parsed IntegerOperand :=
  (variableAt (cursor rows 41)).binary (IntegerOperand.binary .add) (decimal (cursor rows 43) 49)

theorem sumSource {file : OriginalFile} {k rows ctx f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (body : BodyContext f bounds ctx)
    (cat : Visibility.Catalog) (r : Readers file.prefixBytes) :
    (countedInteger (integerLevel file ctx cat ⟨0,0⟩ ctx.scalarNames r .allElements)).At
      (cursor rows 40) (sumAt rows) := by
  have plus := plusToken src
  have left := formalUse (i := 40) (n := 43) src mark body rfl
    (src.head (i := 41) (w := "+") (word := false) rfl (by decide) (by decide)) (by decide)
  have close : lowercase (Cursor.byteAt file.prefixBytes (skip file.prefixBytes (cursor rows 43))) = 41 :=
    src.head (i := 43) (w := ")") (word := false) rfl (by decide) (by decide)
  have digit := digitToken (n := 49) (src.bound 42)
    (src.token (i := 42) (w := "1") (word := true) rfl (by decide))
    (Nat.succ_ne_zero _) (by decide) rfl (by decide) (by decide) close (by unfold EndCode; decide)
  have stop := stopped close (by unfold EndCode; decide)
  have rhs := digit.factor (src.bound 42) (.inl body.mask) cat ⟨0,0⟩ r .allElements stop
  refine ⟨⟨_, left.signed cat r .allElements plus.1, ?_⟩, (by decide : 2 + 0 ≤ ScalarExpression.maxOperands)⟩
  exact TailAt.next plus.2 rhs (TailAt.stop (stop _))

def groupedAt (rows : Rows) : Mixed.Parsed IntegerOperand :=
  (sumAt rows).unary (IntegerOperand.unary .grouped) (cursor rows 44)

theorem groupedSource {file : OriginalFile} {k rows ctx} (src : Script k rows file.prefixBytes)
    (cat : Visibility.Catalog) (r : Readers file.prefixBytes)
    (child : (r.integer .allElements).At (cursor rows 40) (sumAt rows)) :
    (countedInteger (integerLevel file ctx cat ⟨0,0⟩ ctx.scalarNames r .allElements)).At
      (cursor rows 39) (groupedAt rows) := by
  let t := file.prefixBytes
  have opening := src.symbolAt (i := 39) (w := "(") (code := 40) rfl (by decide) (by decide) rfl (by decide)
  have openHere : SymbolAt t (skip t (cursor rows 39)) 40 (cursor rows 40) := by
    unfold SymbolAt
    rw [show skip t (skip t (cursor rows 39)) = skip t (cursor rows 39) from QualifiedNames.skip_idempotent ..]
    exact opening
  have start : Starts t (cursor rows 39) 40 :=
    src.starts (i := 39) (w := "(") (word := false) rfl (by decide) (by decide)
  have close := src.symbolAt (i := 43) (w := ")") (code := 41) rfl (by decide) (by decide) rfl (by decide)
  have stop : Ends t (cursor rows 44) := stopped (n := 59)
    (src.head (i := 44) (w := ";") (word := false) rfl (by decide) (by decide)) (by unfold EndCode; decide)
  have group : (primary file ctx cat ⟨0,0⟩ r .allElements).At
      (skip t (cursor rows 39)) (groupedAt rows) := GroupAt.grouped openHere child close
  exact ⟨⟨_, SignedAt.ordinary start.2.1 start.2.2 (start.unsigned (by decide) (by decide))
    ⟨_, FactorAt.primary (start.stable.plain (by decide)) group, TailAt.stop (stop _)⟩, TailAt.stop (stop _)⟩,
    (by decide : 2 + 0 ≤ ScalarExpression.maxOperands)⟩

theorem incrementRead {file : OriginalFile} {k rows ctx f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (body : BodyContext f bounds ctx)
    (cat model bodies lengths facts) :
    ((reachedSource file ctx cat ⟨0,0⟩ model bodies lengths).integer .allElements facts).read
      (cursor rows 39) = some (groupedAt rows) := by
  apply (Grammar.recognizes _ (src.bound 39)).mpr
  let child := reachedDepth file ctx cat ⟨0,0⟩ model bodies lengths (file.prefixBytes.length + 1)
  apply groupedSource (ctx := ctx) src cat (child.atFlow ctx ⟨0,0⟩ model bodies facts)
  exact sumSource src mark body cat _

end Silver.Dispatch713
