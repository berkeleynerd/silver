module

public import Silver.ScalarOutputReaderSyntax

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader
open Precedence

set_option backward.dsimp.instances true

def primaryBody : Body :=
  ⟨[.cursor .openAfter (.openAt (.localVar .position))],
    .choose (.zero (.localVar .openAfter)) (.read .atom (.localVar .position)) (.read .group (.localVar .openAfter))⟩

def factorBody : Body :=
  let first := CursorTerm.localVar .first
  let after := CursorTerm.localVar .after
  ⟨[.cursor .first (.skipAt (.localVar .position)), .cursor .after (.nameAfter first)],
    .choose (.andThen (.andThen (.nonzero first) (.later after first)) (.word first after "abs"))
      (.absolute (.read .primary after)) (.read .primary (.localVar .position))⟩

def termBody : Body :=
  ⟨[.result .head (.read .factor (.localVar .position))],
    .choose (.zero (.resultAfter .head)) .invalid (.tail .head (.constant .multiplying))⟩

def expressionBody : Body :=
  ⟨[.result .head (.signed (.localVar .position))],
    .choose (.zero (.resultAfter .head)) .invalid (.tail .head (.constant .adding))⟩

def foldBody : Body :=
  let op := CursorTerm.localVar .operator
  let after := CursorTerm.localVar .after
  ⟨[.cursor .operator (.skipAt (.resultAfter .value)), .cursor .after (.binaryAfter op .input)],
    .choose (.zero (.resultAfter .value)) .invalid <|
      .elseIf (.zero after) (.localVar .value) <|
        .binary (.localVar .value)
          (.group <| .choose (.levelIs .multiplying) (.read .factor after) (.read .term after)) op⟩

def tailModelBody : Body :=
  ⟨[.result .next (.fold .value .input)],
    .choose (.atMost (.resultAfter .next) (.resultAfter .value)) (.localVar .next) (.tailModel .next .input)⟩

section Equations
variable (c : PrimitiveCalls) (calls : ReaderCalls frame) (f : frame) (text : Source) (l : Locals)

theorem primary_denotation :
    primaryBody.eval c calls f text l =
      let p := l.cursor .position
      let opened := c.takeOpening text p
      if opened = 0 then calls.read f text .atom p else calls.read f text .group opened := by
  simp [primaryBody, Body.eval, LocalDecl.eval, Locals.atCursor, ValueExpr.eval, Test.eval, CursorTerm.eval]

theorem factor_denotation :
    factorBody.eval c calls f text l =
      let p := l.cursor .position
      let first := c.skipAt text p
      let after := c.nameAfter text first
      if first ≠ 0 ∧ after > first ∧ c.nameIs text first after "abs" then
        c.unary (calls.read f text .primary after) 97
      else calls.read f text .primary p := by
  simp [factorBody, Body.eval, LocalDecl.eval, Locals.atCursor, ValueExpr.eval, Test.eval, CursorTerm.eval, and_assoc]

theorem term_denotation :
    termBody.eval c calls f text l =
      let head := calls.read f text .factor (l.cursor .position)
      if head.after = 0 then fullInvalid else calls.tail f text head .multiplying := by
  simp [termBody, Body.eval, LocalDecl.eval, Locals.atResult, ValueExpr.eval, Test.eval, CursorTerm.eval, LevelTerm.eval]

theorem expression_denotation :
    expressionBody.eval c calls f text l =
      let head := calls.signed f text (l.cursor .position) l.allowSign
      if head.after = 0 then fullInvalid else calls.tail f text head .adding := by
  simp [expressionBody, Body.eval, LocalDecl.eval, Locals.atResult, ValueExpr.eval, Test.eval, CursorTerm.eval, LevelTerm.eval]

theorem fold_denotation :
    foldBody.eval c calls f text l =
      let v := l.result .value
      let op := c.skipAt text v.after
      let after := c.binaryAfter text op l.level
      if v.after = 0 then fullInvalid else if after = 0 then v else
        c.binary v (if l.level = .multiplying then calls.read f text .factor after else calls.read f text .term after)
          (c.lowercase (Cursor.byteAt text op)) := by
  by_cases zero : (l.result .value).after = 0 <;>
    simp [foldBody, Body.eval, LocalDecl.eval, Locals.atCursor, ValueExpr.eval, Test.eval, CursorTerm.eval, LevelTerm.eval, zero]

theorem tailModel_denotation :
    tailModelBody.eval c calls f text l =
      let v := l.result .value
      let next := calls.fold f text v l.level
      if next.after ≤ v.after then next else calls.tailModel f text next l.level := by
  simp [tailModelBody, Body.eval, LocalDecl.eval, Locals.atResult, ValueExpr.eval, Test.eval, CursorTerm.eval, LevelTerm.eval]

end Equations

def modelPrimitives : PrimitiveCalls where
  takeOpening := fun text p => symbol text p 40
  skipAt := skip
  nameAfter := ScalarExpression.nameAfter
  nameIs := fun text first after word => Named.nameIs text first after (word.toList.map Char.toNat)
  binaryAfter := levelTokenEnd
  lowercase := Silver.lowercase
  unary := fullUnaryResult
  binary := fullBinaryResult

theorem factor_model (calls : ReaderCalls frame) (f : frame) (text : Source) (l : Locals) :
    factorBody.eval modelPrimitives calls f text l = factor text (calls.read f text .primary) (l.cursor .position) := by
  rw [factor_denotation]
  let first := skip text (l.cursor .position)
  let after := nameAfter text first
  let present := first ≠ 0 ∧ after > first ∧ Named.nameIs text first after ("abs".toList.map Char.toNat) = true
  change (if present then fullUnaryResult (calls.read f text .primary after) 97 else calls.read f text .primary _) =
    (if (if present then after else 0) = 0 then calls.read f text .primary _
     else fullUnaryResult (calls.read f text .primary (if present then after else 0)) 97)
  by_cases h : present
  · have positive := h.2.1
    simp only [h, ↓reduceIte, show after ≠ 0 by omega]
  · simp [h]

theorem fold_model (calls : ReaderCalls frame) (f : frame) (text : Source) (l : Locals) :
    foldBody.eval modelPrimitives calls f text l =
      fold text l.level (calls.read f text (if l.level = .multiplying then .factor else .term)) (l.result .value) := by
  rw [fold_denotation]
  cases l.level <;> simp [fold, modelPrimitives]

theorem tailModel_model (calls : ReaderCalls frame) (f : frame) (text : Source) (l : Locals)
    (right : Nat → FullResult) (rightBound : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    (bound : (l.result .value).after ≤ text.length + 1)
    (step : calls.fold f text (l.result .value) l.level = fold text l.level right (l.result .value))
    (later : ∀ v, (l.result .value).after < v.after → v.after ≤ text.length + 1 →
      calls.tailModel f text v l.level = tail text l.level right v) :
    tailModelBody.eval modelPrimitives calls f text l = tail text l.level right (l.result .value) := by
  rw [tailModel_denotation, tail_equation rightBound bound]
  dsimp only
  rw [step]
  split
  · rfl
  · apply later _ (Nat.lt_of_not_ge (by assumption))
    have h := foldStep_bound (level := l.level) (value := (l.result .value).toResult)
      (right := fun p => (right p).toResult) rightBound bound
    rwa [← fold_projection] at h

end Silver.ScalarExpression.Native.OutputReader
