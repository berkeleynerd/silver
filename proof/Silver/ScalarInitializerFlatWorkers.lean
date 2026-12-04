module

public import Silver.ScalarInitializerFlatPhysical
public import Silver.ScalarInitializerFlatDefaults

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence TailContracts

/-- Each iteration of the executable Read_Tail computes one Fold_Step and
returns exactly when the cursor ceases to increase. The natural counter is
an upper bound on the remaining number of strictly advancing cursors. -/
def operatorLoop (step : FullResult → FullResult) : Nat → FullResult → FullResult
  | 0, value => step value
  | n + 1, value =>
    let next := step value
    if next.after ≤ value.after then next else operatorLoop step n next

def operatorWorker (text : Source) (level : Level) (right : Nat → FullResult) (value : FullResult) : FullResult :=
  operatorLoop (fold text level right) (text.length + 1 - value.after) value

private theorem operatorLoop_eq {text : Source} (level : Level) (right : Nat → FullResult)
    (bounded : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    (n : Nat) (value : FullResult) (within : value.after ≤ text.length + 1)
    (enough : text.length + 1 - value.after ≤ n) :
    operatorLoop (fold text level right) n value = tail text level right value := by
  have fit (v : FullResult) (ok : v.after ≤ text.length + 1) : (fold text level right v).after ≤ text.length + 1 := by
    change (fold text level right v).toResult.after ≤ _
    rw [fold_projection]
    exact foldStep_bound (level := level) (right := fun p => (right p).toResult) bounded ok
  induction n generalizing value with
  | zero =>
    have next := fit value within
    rw [tail_equation bounded within]
    simp only [operatorLoop, show (fold text level right value).after ≤ value.after by omega, ↓reduceIte]
  | succ n ih =>
    have next := fit value within
    rw [tail_equation bounded within, operatorLoop]
    by_cases stop : (fold text level right value).after ≤ value.after
    · simp only [stop, ↓reduceIte]
    · simp only [stop, ↓reduceIte]
      exact ih _ next (by omega)

theorem operatorWorker_eq {text : Source} (level : Level) (right : Nat → FullResult)
    (bounded : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    (value : FullResult) (within : value.after ≤ text.length + 1) : operatorWorker text level right value = tail text level right value :=
  operatorLoop_eq level right bounded _ value within (Nat.le_refl _)

/-- The executable closed-group loop tests the remaining count and the
returned cursor after each group step. The separate ghost model is groupTail. -/
def groupLoop (step : FullResult → Bool → FullResult) : Nat → FullResult → FullResult
  | 0, value => step value false
  | n + 1, value =>
    let next := step value true
    if next.after = 0 then next else groupLoop step n next

theorem groupLoop_eq {text : Source} (factor term : Nat → FullResult) (n : Nat) (value : FullResult) :
    groupLoop (groupStep text factor term) n value = groupTail text factor term n value := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    simp only [groupLoop, groupTail]
    split
    · rfl
    · exact ih _

def canonical (user : UserCall) : Physical where
  expressionAt := read user
  readers m := {
    read := fun f text kind p =>
      let heads := primary user f text m
      match kind with
      | .atom => AtomSource.evaluate (AtomSource.modelCalls user (indexAt (read user))) f text p m
      | .group => groupAt (primary user) f text m p
      | .primary => heads p
      | .factor => factor text heads p
      | .term => term text heads p
    signed := fun f text p sign => signedTerm text (primary user f text m) p sign
    fold := fun f text v level => fold text level
      (if level = .multiplying then factor text (primary user f text m) else term text (primary user f text m)) v
    tailModel := fun f text v level => tail text level
      (if level = .multiplying then factor text (primary user f text m) else term text (primary user f text m)) v
    tail := fun f text v level => operatorWorker text level
      (if level = .multiplying then factor text (primary user f text m) else term text (primary user f text m)) v }
  groupStepAt m f text := groupStep text (factor text (primary user f text m)) (term text (primary user f text m))
  groupTailAt m f text v n := groupTail text (factor text (primary user f text m)) (term text (primary user f text m)) n v
  closedGroups m f text v n := groupLoop (groupStep text (factor text (primary user f text m)) (term text (primary user f text m))) n v

theorem operandBound (user : UserCall) {f : Frame} {text : Source} (users : UserCursor user f text)
    (metadata : ArrayBindings.ValidTable text f.arrays) (m : ArrayReadMode) (level : Level) (p : Nat) (within : p ≤ text.length + 1) :
    ((if level = .multiplying then factor text (primary user f text m) else term text (primary user f text m)) p).after ≤ text.length + 1 := by
  have here : From true text 0 (primary user f text m) (primary user f text m) :=
    fun q _ h => Matches.identical _ ((primary_cursor user users metadata q m h).lower (Nat.zero_le _))
  cases level with
  | multiplying =>
    rcases (Matches.factorAt here p (Nat.zero_le _) within).cursor with zero | active
    · simp only [↓reduceIte, zero, Nat.zero_le]
    · exact active.2
  | adding =>
    rcases (Matches.termAt here p (Nat.zero_le _) within).cursor with zero | active
    · simp only [reduceCtorEq, ↓reduceIte, zero, Nat.zero_le]
    · exact active.2

theorem canonical_refines (user : UserCall) {f : Frame} {text : Source} (users : UserCursor user f text)
    (metadata : ArrayBindings.ValidTable text f.arrays) (m : ArrayReadMode) :
    Refines ((canonical user).readers m) ((canonical user).groups m) f text where
  operators v level dv := operatorWorker_eq level _ (operandBound user users metadata m level) v dv.2
  closedGroups v n _ _ := groupLoop_eq _ _ n v

end Silver.ScalarExpression.Native.OutputReader.FlatReader
