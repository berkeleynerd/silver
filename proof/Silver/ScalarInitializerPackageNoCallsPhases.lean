module

public import Silver.ScalarInitializerPackageNoCallsInteger

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open ScalarReadEffects ScalarExpression ScalarExpression.Native ScalarExpression.Native.OutputReader
open ScalarExpression.Precedence

/-- All the callbacks here are the Integer helper calls at one unchanged
declaration frame. A delimiter preserves the accumulator's existing effects. -/
def NoReads (reader : Nat → FullResult) : Prop := ∀ p, (reader p).reads = noReads

private theorem unary_reads {v : FullResult} (h : v.reads = noReads) (op : Nat) :
    (fullUnaryResult v op).reads = noReads := by simp [fullUnaryResult, h]

private theorem binary_reads {l r : FullResult} (a : l.reads = noReads) (b : r.reads = noReads) (op : Nat) :
    (fullBinaryResult l r op).reads = noReads := by
  simp [fullBinaryResult, a, b, show unionReads noReads noReads = noReads by decide +kernel]

private theorem fold_reads {text level right v} (h : NoReads right) (empty : v.reads = noReads) :
    (fold text level right v).reads = noReads := by
  unfold fold
  dsimp only
  split
  · rfl
  · split
    · exact empty
    · exact binary_reads empty (h _) _

private theorem tail_reads {text level right v} (h : NoReads right) (empty : v.reads = noReads) :
    (tail text level right v).reads = noReads := by
  rw [tail]
  split
  · exact fold_reads h empty
  · split
    · exact tail_reads h (fold_reads h empty)
    · rfl
termination_by text.length + 1 - v.after

theorem factor_reads {text primary} (h : NoReads primary) : NoReads (factor text primary) := by
  intro p
  unfold factor
  dsimp only
  split
  · exact h _
  · exact unary_reads (h _) _

theorem term_reads {text primary} (h : NoReads primary) : NoReads (term text primary) := by
  intro p
  unfold term
  dsimp only
  split
  · rfl
  · exact tail_reads (factor_reads h) (factor_reads h _)

private theorem signed_reads {text primary} (h : NoReads primary) (p : Nat) (sign : Bool) :
    (signedTerm text primary p sign).reads = noReads := by
  unfold signedTerm
  dsimp only
  repeat' first | rfl | exact term_reads h _ | exact unary_reads (term_reads h _) _ | split

theorem expression_reads {text primary} (h : NoReads primary) (p : Nat) (sign : Bool) :
    (expression text primary p sign).reads = noReads := by
  unfold expression
  dsimp only
  split
  · rfl
  · exact tail_reads (term_reads h) (signed_reads h _ _)

private theorem close_reads {text v} (h : v.reads = noReads) : (fullCloseResult text v).reads = noReads := by
  simp [fullCloseResult, h]

private theorem groupStep_reads {text f t v} (factors : NoReads f) (terms : NoReads t)
    (empty : v.reads = noReads) (outer : Bool) : (OutputReader.groupStep text f t v outer).reads = noReads := by
  unfold OutputReader.groupStep
  dsimp only
  repeat' first | rfl | exact close_reads empty | exact tail_reads terms (tail_reads factors (close_reads empty)) | split

private theorem groupTail_reads {text f t} (factors : NoReads f) (terms : NoReads t) (count : Nat)
    (v : FullResult) (empty : v.reads = noReads) : (groupTail text f t count v).reads = noReads := by
  induction count generalizing v with
  | zero => exact groupStep_reads factors terms empty false
  | succ n ih =>
      simp only [groupTail]
      split
      · exact groupStep_reads factors terms empty true
      · exact ih _ (groupStep_reads factors terms empty true)

theorem group_reads {text f t inner} (factors : NoReads f) (terms : NoReads t) (children : NoReads inner)
    (p : Nat) (bounded : p ≤ text.length + 1) : (group text f t inner p bounded).reads = noReads := by
  unfold group
  dsimp only
  split
  · rfl
  · exact groupTail_reads factors terms _ _ (children _)

theorem of_fields {v : FullResult} {ordinary : ScalarExpression.Result}
    (value : v.toResult = ordinary) (empty : v.reads = noReads) : v = unobserved ordinary := by
  cases v
  cases value
  cases empty
  rfl

end Silver.ScalarFunctions.Initializers.PackageNoCalls
