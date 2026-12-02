module

public import Silver.ScalarOutputReaderContracts
public import Silver.ScalarInitializerFlatPhysical
public import Silver.ScalarCallConditionNativeWorkers

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.Contracts
open Precedence FlatReader TailContracts
open ScalarFunctions.Occurrence.Mixed

/-- The three policy projections used by Valid_Read_Effect are shared with the
condition workers. No role narrows the region of the captured interval store. -/
def effectInputs (c : Predicate.Native.Context) (f : Frame) (text : Source) (mode : ArrayReadMode) :
    ConditionNative.Workers.Inputs :=
  ⟨text, c, f.initials, f.catalog, ⟨⟨f.maskFirst, f.maskAfter⟩, mode, f.watch⟩⟩

def effectResult (inputs : ConditionNative.Workers.Inputs) (v : FullResult) : Prop :=
  inputs.validReads v.reads ∧ (v.after = 0 → v.reads = ScalarReadEffects.noReads)

def PositionHelper.result (h : PositionHelper) (a : Physical) (f : Frame) (text : Source) (mode : ArrayReadMode)
    (p target : Nat) (sign : Bool) : FullResult :=
  match h with
  | .arrayAtom => indexAt a.expressionAt f text p target
  | .atom => (a.readers mode).read f text .atom p
  | .group => (a.readers mode).read f text .group p
  | .primary => a.primaries f text mode p
  | .factor => (a.readers mode).read f text .factor p
  | .term => (a.readers mode).read f text .term p
  | .signed => (a.readers mode).signed f text p sign
  | .expression => a.expressionAt f text p sign mode

def PositionHelper.domain (h : PositionHelper) (f : Frame) (text : Source) (p target : Nat) : Prop :=
  p ≤ text.length + 1 ∧ (h = .group → 0 < p) ∧
    (h = .arrayAtom → 0 < target ∧ target ≤ f.arrays.items.length)

def positionPost (text : Source) (p : Nat) (v : FullResult) : Prop :=
  v.after = 0 ∨ p < v.after ∧ v.after ≤ text.length + 1 ∧ 0 < v.operands

def ValueHelper.result (h : ValueHelper) (a : Physical) (f : Frame) (text : Source) (mode : ArrayReadMode)
    (v : FullResult) (level : Level) (outer : Bool) (n : Nat) : FullResult :=
  match h with
  | .fold => (a.readers mode).fold f text v level
  | .tail => (a.readers mode).tailModel f text v level
  | .groupStep => a.groupStepAt mode f text v outer
  | .groupTail => a.groupTailAt mode f text v n

def ValueHelper.post (h : ValueHelper) (text : Source) (v out : FullResult) : Prop :=
  out.after = 0 ∨ (h = .fold ∧ out = v) ∨
    (if h = .tail then v.after ≤ out.after else v.after < out.after) ∧
      out.after ≤ text.length + 1 ∧ v.operands ≤ out.operands

/-- The result subtype supplies machine bounds independently of the runtime
and Static postconditions. The signed, ordinary and indexed calls all use
the same catalogue, masks, physical interval store and array-read policy. -/
structure Verified (a : Physical) (c : Predicate.Native.Context) (f : Frame) (text : Source) (mode : ArrayReadMode) : Prop where
  position : ∀ h : PositionHelper, ∀ p target sign, h.domain f text p target →
    let out := h.result a f text mode p target sign
    out.Typed ∧ positionPost text p out ∧ effectResult (effectInputs c f text mode) out
  value : ∀ h : ValueHelper, ∀ v level outer n, ValueDomain text v →
    (h = .groupTail → n ≤ Silver.Integer.maxValue.toNat) →
    let out := h.result a f text mode v level outer n
    out.Typed ∧ h.post text v out ∧ ((effectInputs c f text mode).validReads v.reads → effectResult (effectInputs c f text mode) out)

theorem position_domain {text : Source} {p : Nat} {v : FullResult}
    (typed : v.Typed) (post : positionPost text p v) : ValueDomain text v := by
  refine ⟨typed, ?_⟩
  rcases post with zero | yes
  · rw [zero]; exact Nat.zero_le _
  · exact yes.2.1

theorem value_domain {h : ValueHelper} {text : Source} {v out : FullResult} (before : ValueDomain text v)
    (typed : out.Typed) (post : h.post text v out) : ValueDomain text out := by
  refine ⟨typed, ?_⟩
  rcases post with zero | unchanged | yes
  · rw [zero]; exact Nat.zero_le _
  · rw [unchanged.2]; exact before.2
  · exact yes.2.1

/-- The whole-reader interpretation only needs the bounded native returns.
Each one follows from its own declaration. The executable operator tail
inherits its bounded result from the ghost tail by full record equality. -/
theorem Verified.returns {a : Physical} {c : Predicate.Native.Context} {f : Frame} {text : Source}
    {m : ArrayReadMode} (v : Verified a c f text m) (workers : Refines (a.readers m) (a.groups m) f text) :
    Returns a f text m where
  operand level p bound := by
    cases level with
    | adding =>
      have post := v.position .term p 0 true ⟨bound, by simp, by simp⟩
      exact position_domain post.1 post.2.1
    | multiplying =>
      have post := v.position .factor p 0 true ⟨bound, by simp, by simp⟩
      exact position_domain post.1 post.2.1
  signed p sign bound := by
    have post := v.position .signed p 0 sign ⟨bound, by simp, by simp⟩
    exact position_domain post.1 post.2.1
  integer p sign bound := by
    have post := v.position .expression p 0 sign ⟨bound, by simp, by simp⟩
    exact position_domain post.1 post.2.1
  operators value level before := by
    rw [workers.operators value level before]
    have post := v.value .tail value level false 0 before (by simp)
    exact value_domain (h := .tail) before post.1 post.2.1
  fold value level before := (v.value .fold value level false 0 before (by simp)).1
  step value outer before := by
    have post := v.value .groupStep value .adding outer 0 before (by simp)
    exact value_domain (h := .groupStep) before post.1 post.2.1

/-- The surrounding interpreter supplies only the public read domain and
the callee contracts proved over it. The default no-functions catalogue
does not require matching caller context/flow/tables. -/
def VerifiedOn (a : Physical) : Prop :=
  ∀ c f text mode, FrameDomain text c f → Verified a c f text mode

end Silver.ScalarExpression.Native.OutputReader.Contracts
