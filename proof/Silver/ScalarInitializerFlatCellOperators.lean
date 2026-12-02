module

public import Silver.ScalarInitializerFlatWitness
public import Silver.ScalarInitializerStaticBoundCells

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader.StaticCalls
open Precedence ArrayBindings.InitializerCells

/-- A static successful bound exposes its complete value record. Two
nonstatic results can have unrelated cursors, operand counts and intervals. -/
inductive Related (l r : FullResult) : Prop where
  | fields : l.toResult = r.toResult → Related l r
  | dynamic : l.isStatic = false → r.isStatic = false → Related l r

theorem Related.of_observed {l r : FullResult} (h : StaticBounds.observed l.toResult = StaticBounds.observed r.toResult) :
    Related l r := by
  cases a : l.isStatic <;> cases b : r.isStatic
  · exact .dynamic a b
  · simp [StaticBounds.observed, a, b] at h
  · simp [StaticBounds.observed, a, b] at h
  · exact .fields (by simpa [StaticBounds.observed, a, b] using h)

theorem Related.observed {l r : FullResult} (h : Related l r) :
    StaticBounds.observed l.toResult = StaticBounds.observed r.toResult := by
  cases h with
  | fields eq => rw [eq]
  | dynamic a b => simp [StaticBounds.observed, a, b]

def At (text : Source) (low : Nat) (left right : Nat → FullResult) : Prop :=
  ∀ q, low ≤ q → q ≤ text.length + 1 → Related (left q) (right q)

private theorem guarded_dynamic (failure : Prop) [Decidable failure] (value : Result) (h : value.isStatic = false) :
    (if failure then invalid else value).isStatic = false := by
  split <;> first | rfl | exact h

private theorem unary_dynamic {x : FullResult} (op : Nat) (dynamic : x.isStatic = false) :
    (fullUnaryResult x op).isStatic = false := by
  change (unaryOperatorResult x.toResult op).isStatic = false
  unfold unaryOperatorResult
  apply guarded_dynamic
  exact dynamic

private theorem binary_dynamic {l r : FullResult} (op : Nat) (dynamic : l.isStatic = false ∨ r.isStatic = false) :
    (fullBinaryResult l r op).isStatic = false := by
  change (binaryResult l.toResult r.toResult op).isStatic = false
  unfold binaryResult
  apply guarded_dynamic
  change (l.isStatic && r.isStatic) = false
  rcases dynamic with h | h <;> simp [h]

theorem close_dynamic {v : FullResult} (t : Source) (dynamic : v.isStatic = false) :
    (fullCloseResult t v).isStatic = false := by
  change (closeResult t v.toResult).isStatic = false
  unfold closeResult
  apply guarded_dynamic
  exact dynamic

theorem Related.unary {l r} (h : Related l r) (op : Nat) : Related (fullUnaryResult l op) (fullUnaryResult r op) := by
  cases h with
  | fields eq => exact .fields (congrArg (fun x => unaryOperatorResult x op) eq)
  | dynamic a b => exact .dynamic (unary_dynamic op a) (unary_dynamic op b)

theorem Related.binary {a b c d} (l : Related a b) (r : Related c d) (op : Nat) :
    Related (fullBinaryResult a c op) (fullBinaryResult b d op) := by
  cases l with
  | dynamic x y => exact .dynamic (binary_dynamic op (Or.inl x)) (binary_dynamic op (Or.inl y))
  | fields eq =>
    cases r with
    | dynamic x y => exact .dynamic (binary_dynamic op (Or.inr x)) (binary_dynamic op (Or.inr y))
    | fields eq' =>
      apply Related.fields
      change binaryResult a.toResult c.toResult op = binaryResult b.toResult d.toResult op
      rw [eq, eq']

theorem fold_dynamic {t : Source} {level : Level} {right : Nat → FullResult} {v : FullResult} (h : v.isStatic = false) :
    (fold t level right v).isStatic = false := by
  unfold fold
  dsimp only
  split
  · rfl
  · split
    · exact h
    · exact binary_dynamic _ (Or.inl h)

theorem tail_dynamic {t : Source} {level : Level} {right : Nat → FullResult} {v : FullResult} (h : v.isStatic = false) :
    (tail t level right v).isStatic = false := by
  rw [tail]
  split
  · exact fold_dynamic h
  · split
    · exact tail_dynamic (fold_dynamic h)
    · rfl
termination_by t.length + 1 - v.after

private theorem tail_after_dynamic {t : Source} {level : Level} {right : Nat → FullResult} {v : FullResult}
    (h : (fold t level right v).isStatic = false) : (tail t level right v).isStatic = false := by
  rw [tail]
  split
  · exact h
  · split
    · exact tail_dynamic h
    · rfl

private theorem fold_at {t k left right} (read : At t k left right) {a b : FullResult} (h : Related a b)
    (cursor : CursorFrom t k b.after) (level : Level) : Related (fold t level left a) (fold t level right b) := by
  cases h with
  | dynamic da db => exact .dynamic (fold_dynamic da) (fold_dynamic db)
  | fields eq =>
    have ends := congrArg Result.after eq
    simp only [fold, ends, levelTokenEnd_eq]
    split
    · exact .fields rfl
    · rename_i active
      split
      · exact .fields eq
      · rename_i op
        obtain ⟨low, limit⟩ := cursor.resolve_left active
        have advance := skip_bounds t b.after limit
        have token := binaryToken_bounds (operatorAfter_sound op).terminal
        exact (Related.fields eq).binary (read _ (by omega) token.2.2) _

theorem tail_at {t k left right} (read : At t k left right) (spans : From false t k right right)
    {a b : FullResult} (h : Related a b) (cursor : CursorFrom t k b.after) (level : Level) :
    Related (tail t level left a) (tail t level right b) := by
  cases h with
  | dynamic x y => exact .dynamic (tail_dynamic x) (tail_dynamic y)
  | fields eq =>
    cases fold_at read (.fields eq) cursor level with
    | dynamic x y => exact .dynamic (tail_after_dynamic x) (tail_after_dynamic y)
    | fields next =>
      have ends := congrArg Result.after eq
      have nextEnds := congrArg Result.after next
      have span := (Matches.foldAt spans (Matches.identical b cursor) level).cursor
      conv => lhs; rw [tail]
      conv => rhs; rw [tail]
      simp only [ends, nextEnds]
      split
      · exact .fields next
      · split
        · exact tail_at read spans (.fields next) span level
        · exact .fields rfl
termination_by t.length + 1 - b.after
decreasing_by assumption

/-- Term, expression and the product inside a resumed group all guard the
operator chain with the head's cursor. A failed or dynamic head cannot become
a static result even when the two guard outcomes differ. -/
theorem guarded_tail {t k left right} (read : At t k left right) (spans : From false t k right right)
    {a b : FullResult} (h : Related a b) (cursor : CursorFrom t k b.after) (level : Level) :
    Related (if a.after = 0 then fullInvalid else tail t level left a)
      (if b.after = 0 then fullInvalid else tail t level right b) := by
  cases h with
  | fields eq =>
    rw [show a.after = b.after from congrArg Result.after eq]
    split
    · exact .fields rfl
    · exact tail_at read spans (.fields eq) cursor _
  | dynamic da db =>
    exact .dynamic (by split; rfl; exact tail_dynamic da) (by split; rfl; exact tail_dynamic db)

theorem factor_at {t k left right} (read : At t k left right) : At t k (factor t left) (factor t right) := by
  intro p low within
  simp only [factor]
  split
  · exact read _ low within
  · rename_i present
    have span := (wordAfter_sound present).bounds
    have skipped := skip_bounds t p within
    exact (read _ (by omega) span.2).unary _

theorem term_at {t k left right} (read : At t k left right) (spans : From false t k right right) :
    At t k (term t left) (term t right) :=
  fun p low within => guarded_tail (factor_at read) (Matches.factorAt spans)
    (factor_at read p low within) (Matches.factorAt spans p low within).cursor .multiplying

theorem signed_at {t k left right} (read : At t k left right) (spans : From false t k right right) (p : Nat)
    (low : k ≤ p) (within : p ≤ t.length + 1) (sign : Bool) :
    Related (signedTerm t left p sign) (signedTerm t right p sign) := by
  simp only [signedTerm]
  split
  · exact .fields rfl
  · rename_i goodFirst
    have skipped := skip_bounds t p within
    split
    · exact term_at read spans _ (by omega) skipped.2
    · split
      · exact .fields rfl
      · have start := skip_bounds t (skip t p + 1) (by omega)
        split
        · exact .fields rfl
        · exact (term_at read spans _ (by omega) start.2).unary _

theorem expression_at {t k left right} (read : At t k left right) (spans : From false t k right right)
    (p : Nat) (low : k ≤ p) (within : p ≤ t.length + 1) (sign : Bool) :
    Related (expression t left p sign) (expression t right p sign) :=
  guarded_tail (term_at read spans) (Matches.termAt spans) (signed_at read spans p low within sign)
    (Matches.signedAt spans p low within sign).cursor .adding

end Silver.ScalarExpression.Native.OutputReader.FlatReader.StaticCalls
