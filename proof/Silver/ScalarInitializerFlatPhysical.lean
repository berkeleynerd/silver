module

public import Silver.ScalarInitializerFlatRecursion
public import Silver.ScalarCallConditionNativeIntegerContracts

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence TailContracts

set_option backward.dsimp.instances true
open ScalarFunctions.Initializers.PackageNoCalls (groupCallbacks groupEntry)

/-- The executable tail and the ghost recurrence have independent return
functions, both here and inside ReaderCalls. Group and subscript expression
calls forward to the same public Integer function. -/
structure Physical where
  readers : ArrayReadMode → ReaderCalls Frame
  expressionAt : Frame → Source → Nat → Bool → ArrayReadMode → FullResult
  groupStepAt : ArrayReadMode → Frame → Source → FullResult → Bool → FullResult
  groupTailAt : ArrayReadMode → Frame → Source → FullResult → Nat → FullResult
  closedGroups : ArrayReadMode → Frame → Source → FullResult → Nat → FullResult

def Physical.primaries (a : Physical) : Primary := fun f text mode => (a.readers mode).read f text .primary

def Physical.groups (a : Physical) (mode : ArrayReadMode) : GroupSource.Calls Frame where
  close := fullCloseResult
  openings text p := if within : p ≤ text.length + 1 then openings text p 0 within else ⟨0, 0⟩
  integer f text p sign := a.expressionAt f text p sign mode
  tail := (a.readers mode).tail
  step := a.groupStepAt mode
  tailModel := a.groupTailAt mode
  closedGroups := a.closedGroups mode

def Physical.signCalls (a : Physical) (m : ArrayReadMode) : SignedSource.Calls Frame :=
  { SignedSource.modelCalls (fun f text => a.primaries f text m) with term := fun f text => (a.readers m).read f text .term }

def positionLocals (p : Nat) (sign : Bool) : Locals := ⟨fun _ => p, fun _ => fullInvalid, .adding, sign⟩

/-- Equations for the actual declarations selected by the source checks. Each
equation executes its own body with the other original functions as imports.
The read workers' contract equalities are supplied separately. -/
structure BodyEquations (a : Physical) (user : UserCall) (f : Frame) (text : Source) (m : ArrayReadMode) : Prop where
  atom : ∀ p, p ≤ text.length + 1 → (a.readers m).read f text .atom p =
    AtomSource.evaluate (AtomSource.modelCalls user (indexAt a.expressionAt)) f text p m
  group : ∀ p, 0 < p → p ≤ text.length + 1 → (a.readers m).read f text .group p =
    GroupSource.groupBody.eval (a.groups m) f text (groupEntry p)
  primary : ∀ p, p ≤ text.length + 1 → (a.readers m).read f text .primary p =
    primaryBody.eval modelPrimitives (a.readers m) f text (positionLocals p false)
  factor : ∀ p, p ≤ text.length + 1 → (a.readers m).read f text .factor p =
    factorBody.eval modelPrimitives (a.readers m) f text (positionLocals p false)
  term : ∀ p, p ≤ text.length + 1 → (a.readers m).read f text .term p =
    termBody.eval modelPrimitives (a.readers m) f text (positionLocals p false)
  signed : ∀ p sign, p ≤ text.length + 1 → (a.readers m).signed f text p sign =
    SignedSource.implementation.eval (a.signCalls m) f text ⟨p, 0, 0, ScalarLiteral.invalid, sign⟩
  integer : ∀ p sign, p ≤ text.length + 1 → a.expressionAt f text p sign m =
    expressionBody.eval modelPrimitives (a.readers m) f text (positionLocals p sign)
  fold : ∀ v level, ValueDomain text v → (a.readers m).fold f text v level =
    foldBody.eval modelPrimitives (a.readers m) f text (operatorLocals v level)
  operatorModel : ∀ v level, ValueDomain text v → (a.readers m).tailModel f text v level =
    tailModelBody.eval modelPrimitives (a.readers m) f text (operatorLocals v level)
  step : ∀ v outer, ValueDomain text v → a.groupStepAt m f text v outer =
    GroupSource.stepBody.eval (a.groups m) f text {groupState v 0 with hasOuter := outer}
  groupModel : ∀ v n, ValueDomain text v → NaturalArgument n → a.groupTailAt m f text v n =
    GroupSource.tailBody.eval (a.groups m) f text (groupState v n)

/-- Widths of the native result fields and upper cursor bounds used when
passing a returned record to the next helper. -/
structure Returns (a : Physical) (f : Frame) (text : Source) (m : ArrayReadMode) : Prop where
  operand : ∀ (level : Level) p, p ≤ text.length + 1 → ValueDomain text
    ((a.readers m).read f text (if level = .multiplying then .factor else .term) p)
  signed : ∀ p sign, p ≤ text.length + 1 → ValueDomain text ((a.readers m).signed f text p sign)
  integer : ∀ p sign, p ≤ text.length + 1 → ValueDomain text (a.expressionAt f text p sign m)
  operators : ∀ v level, ValueDomain text v → ValueDomain text ((a.readers m).tail f text v level)
  fold : ∀ v level, ValueDomain text v → ((a.readers m).fold f text v level).Typed
  step : ∀ v outer, ValueDomain text v → ValueDomain text (a.groupStepAt m f text v outer)

namespace BodyEquations

variable {a : Physical} {user : UserCall} {f : Frame} {text : Source} {m : ArrayReadMode}
variable (b : BodyEquations a user f text m) (rt : Returns a f text m) (workers : Refines (a.readers m) (a.groups m) f text)

include b in
theorem factor_eq {p : Nat} (within : p ≤ text.length + 1) :
    (a.readers m).read f text .factor p = OutputReader.factor text (a.primaries f text m) p := by
  rw [b.factor p within, factor_model]
  rfl

include b rt workers

theorem operator_eq (level : Level) (v : FullResult) (dv : ValueDomain text v) :
    (a.readers m).tail f text v level =
      tail text level ((a.readers m).read f text (if level = .multiplying then .factor else .term)) v := by
  apply TailContracts.read_tail workers _ _ (fun p within => (rt.operand level p within).2)
  · intro value domain
    rw [b.fold value level domain, fold_model]
    rfl
  · exact fun value domain => rt.fold value level domain
  · exact fun value domain => b.operatorModel value level domain
  · exact dv

private theorem substituteTail (level : Level) (v : FullResult) (dv : ValueDomain text v)
    (operand : Nat → FullResult) (same : ∀ p, p ≤ text.length + 1 →
      (a.readers m).read f text (if level = .multiplying then .factor else .term) p = operand p) :
    (a.readers m).tail f text v level = tail text level operand v := by
  rw [b.operator_eq rt workers level v dv]
  apply (Matches.tailAt (e := true) (k := 0) ?_ (Matches.identical v (Or.inr ⟨Nat.zero_le _, dv.2⟩)) level).same
  intro q _ h
  have equal := same q h
  exact ⟨equal, Or.inr ⟨Nat.zero_le _, equal ▸ (rt.operand level q h).2⟩⟩

theorem multiply_eq (v : FullResult) (dv : ValueDomain text v) :
    (a.readers m).tail f text v .multiplying = tail text .multiplying (OutputReader.factor text (a.primaries f text m)) v :=
  b.substituteTail rt workers _ _ dv _ (fun _ within => b.factor_eq within)

theorem term_eq {p : Nat} (within : p ≤ text.length + 1) :
    (a.readers m).read f text .term p = OutputReader.term text (a.primaries f text m) p := by
  rw [b.term p within, term_denotation]
  let head := (a.readers m).read f text .factor p
  let operand := OutputReader.factor text (a.primaries f text m)
  have step := b.multiply_eq rt workers head (rt.operand .multiplying p within)
  exact (congrArg (fun out => if head.after = 0 then fullInvalid else out) step).trans
    (congrArg (fun v : FullResult => if v.after = 0 then fullInvalid else tail text .multiplying operand v) (b.factor_eq within))

theorem add_eq (v : FullResult) (dv : ValueDomain text v) :
    (a.readers m).tail f text v .adding = tail text .adding (OutputReader.term text (a.primaries f text m)) v :=
  b.substituteTail rt workers _ _ dv _ (fun _ within => b.term_eq rt workers within)

theorem signed_eq {p : Nat} (within : p ≤ text.length + 1) (sign : Bool) :
    (a.readers m).signed f text p sign = signedTerm text (a.primaries f text m) p sign := by
  rw [b.signed p sign within, SignedSource.denotation]
  have first := skip_bounds text p within
  by_cases outside : skip text p = 0 ∨ skip text p > text.length
  · simp +instances only [Physical.signCalls, SignedSource.modelCalls, signedTerm, outside, ↓reduceIte]
  · have start := skip_bounds text (skip text p + 1) (by omega)
    simp +instances only [Physical.signCalls, SignedSource.modelCalls, signedTerm, outside, ↓reduceIte,
      b.term_eq rt workers first.2, b.term_eq rt workers start.2]

theorem integer_eq {p : Nat} (within : p ≤ text.length + 1) (sign : Bool) :
    a.expressionAt f text p sign m = FlatReader.integer a.primaries f text p sign m := by
  rw [b.integer p sign within, expression_denotation]
  let head := (a.readers m).signed f text p sign
  let operand := OutputReader.term text (a.primaries f text m)
  have step := b.add_eq rt workers head (rt.signed p sign within)
  exact (congrArg (fun out => if head.after = 0 then fullInvalid else out) step).trans
    (congrArg (fun v : FullResult => if v.after = 0 then fullInvalid else tail text .adding operand v) (b.signed_eq rt workers within sign))

end BodyEquations
end Silver.ScalarExpression.Native.OutputReader.FlatReader
