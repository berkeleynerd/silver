module

public import Silver.ScalarInitializerFlatExecution
public import Silver.ScalarInitializerFlatDefaults

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence TailContracts ScalarReadEffects

set_option backward.dsimp.instances true

theorem invalidDomain (text : Source) : ValueDomain text fullInvalid :=
  ⟨⟨invalid_type, noReads_canonical⟩, Nat.zero_le _⟩

theorem unaryDomain {text : Source} {v : FullResult} (d : ValueDomain text v) (op : Nat) :
    ValueDomain text (fullUnaryResult v op) := by
  have shape (c : Integer.CheckResult) (bounded : c.bounds.Bounded) :
      ValueDomain text
        ⟨if v.after = 0 ∨ c.safe = false then invalid else {v.toResult with bounds := c.bounds},
          if (if v.after = 0 ∨ c.safe = false then invalid else {v.toResult with bounds := c.bounds}).after = 0
            then noReads else v.reads⟩ := by
    by_cases failed : v.after = 0 ∨ c.safe = false
    · simp only [failed, ↓reduceIte, invalid]
      exact invalidDomain text
    · simp only [ite_eq_right failed]
      simp only [ite_eq_right (not_or.mp failed).1]
      exact ⟨⟨⟨d.1.1.1, bounded, d.1.1.2.2⟩, d.1.2⟩, d.2⟩
  apply shape
  split
  · exact d.1.1.2.1
  · split
    · exact Integer.checkedNegate_bounded _
    · split
      · exact Integer.checkedAbsolute_bounded _
      · exact Integer.Interval.empty_bounded

theorem binaryDomain {text : Source} {l r : FullResult} (dl : ValueDomain text l) (dr : ValueDomain text r) (op : Nat) :
    ValueDomain text (fullBinaryResult l r op) := by
  refine ⟨⟨binary_result_type dl.1.1 dr.1.1 _, ?_⟩, ?_⟩
  · simp only [fullBinaryResult]
    split
    · exact noReads_canonical
    · exact unionReads_canonical ..
  · rcases binary_result_after l.toResult r.toResult op with z | kept
    · change (binaryResult _ _ _).after ≤ _
      rw [z]; exact Nat.zero_le _
    · change (binaryResult _ _ _).after ≤ _
      rw [kept]; exact dr.2

theorem literalDomain {text : Source} (valid : ValidText text) {p : Nat} (within : p ≤ text.length + 1) (sign : Bool) :
    ValueDomain text (fullLiteralResult (ScalarLiteral.read text p) sign) := by
  refine ⟨⟨literal_result_type (literal_read_type valid within) sign, noReads_canonical⟩, ?_⟩
  change (literalResult _ _).after ≤ _
  rcases literal_result_after (ScalarLiteral.read text p) sign with z | kept
  · rw [z]; exact Nat.zero_le _
  · rw [kept]; exact (literal_read_bounds within).1

def ReaderDomain (text : Source) (reader : Nat → FullResult) : Prop := ∀ p, p ≤ text.length + 1 → ValueDomain text (reader p)

theorem foldDomain {text : Source} {right : Nat → FullResult} (rightDomain : ReaderDomain text right)
    {v : FullResult} (dv : ValueDomain text v) (level : Level) : ValueDomain text (fold text level right v) := by
  simp only [fold, levelTokenEnd_eq]
  split
  · exact invalidDomain text
  · split
    · exact dv
    · rename_i present
      exact binaryDomain dv (rightDomain _ (binaryToken_bounds (operatorAfter_sound present).terminal).2.2) _

theorem tailDomain {text : Source} {right : Nat → FullResult} (rightDomain : ReaderDomain text right)
    {v : FullResult} (dv : ValueDomain text v) (level : Level) : ValueDomain text (tail text level right v) := by
  rw [tail]
  split
  · exact foldDomain rightDomain dv level
  · split
    · exact tailDomain rightDomain (foldDomain rightDomain dv level) level
    · exact invalidDomain text
termination_by text.length + 1 - v.after

theorem factorDomain {text : Source} {heads : Nat → FullResult} (valid : ReaderDomain text heads) :
    ReaderDomain text (factor text heads) := by
  intro p within
  simp only [factor]
  split
  · exact valid p within
  · rename_i present
    exact unaryDomain (valid _ (wordAfter_sound present).bounds.2) _

theorem termDomain {text : Source} {heads : Nat → FullResult} (valid : ReaderDomain text heads) :
    ReaderDomain text (term text heads) := by
  intro p within
  simp only [term]
  split
  · exact invalidDomain text
  · exact tailDomain (factorDomain valid) (factorDomain valid p within) _

theorem signedDomain {text : Source} {heads : Nat → FullResult} (valid : ValidText text) (base : ReaderDomain text heads)
    {p : Nat} (within : p ≤ text.length + 1) (sign : Bool) : ValueDomain text (signedTerm text heads p sign) := by
  simp only [signedTerm]
  split
  · exact invalidDomain _
  · rename_i first
    split
    · exact termDomain base _ (skip_bounds text p within).2
    · split
      · exact invalidDomain _
      · have start := (skip_bounds text (skip text p + 1) (by omega)).2
        split
        · exact literalDomain valid start _
        · exact unaryDomain (termDomain base _ start) _

theorem expressionDomain {text : Source} {heads : Nat → FullResult} (valid : ValidText text) (base : ReaderDomain text heads)
    {p : Nat} (within : p ≤ text.length + 1) (sign : Bool) : ValueDomain text (expression text heads p sign) := by
  simp only [expression]
  split
  · exact invalidDomain _
  · exact tailDomain (termDomain base) (signedDomain valid base within sign) _

theorem stepDomain {text : Source} {heads : Nat → FullResult} (valid : ValidText text) (base : ReaderDomain text heads)
    {v : FullResult} (dv : ValueDomain text v) (outer : Bool) :
    ValueDomain text (groupStep text (factor text heads) (term text heads) v outer) := by
  simp only [groupStep]
  have closed := closeDomain valid dv
  split
  · exact invalidDomain _
  · split
    · exact closed
    · split
      · exact invalidDomain _
      · exact tailDomain (termDomain base) (tailDomain (factorDomain base) closed _) _

private theorem summaryType (names : Environment) (rs : Integer.Ranges) (parsed : Option Parsed)
    (upper : (summarizeIn names rs parsed).after ≤ 4097) : ResultType (summarizeIn names rs parsed) := by
  cases parsed with
  | none => exact invalid_type
  | some value =>
    simp only [summarizeIn] at upper ⊢
    split
    · exact invalid_type
    · rename_i good
      cases inferred : value.expression.infer rs with
      | none => exact invalid_type
      | some interval =>
        simp only [ite_eq_right good, inferred] at upper
        exact ⟨upper, Integer.Expr.infer_bounded inferred, Nat.le_of_not_gt (not_or.mp good).2⟩

theorem defaultPrimaryDomain (user : UserCall) {f : Frame} {text : Source} {values : ArrayBindings.Initials}
    (domain : TableFrame f text values) (watch : f.watch = none) (mode : ArrayReadMode) : ReaderDomain text (primary user f text mode) := by
  intro p within
  have same :=  primary_singletons user domain p mode within
  have w := primary_quiet user domain.role watch text p mode
  have upper : (primarySummary f text values mode p).after ≤ text.length + 1 := by
    rcases summary_cursor f text values mode within with z | kept
    · change (primarySummary f text values mode p).after = 0 at z; rw [z]; exact Nat.zero_le _
    · exact kept.2
  have bounded : (primarySummary f text values mode p).after ≤ 4097 := by
    have limit := domain.validText.2
    omega
  have numeric : ResultType (primarySummary f text values mode p) := summaryType _ _ _ bounded
  exact ⟨⟨same ▸ numeric, w ▸ noReads_canonical⟩, congrArg Result.after same ▸ upper⟩

end Silver.ScalarExpression.Native.OutputReader.FlatReader
