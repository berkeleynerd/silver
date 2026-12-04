module

public import Silver.PredicateExecution

@[expose] public section

namespace Silver.ProcedureEffects
open PathFacts Sequence

/-- The scanner records possible output and guaranteed rejection separately.
Both concern the events of this invocation on invalid input. -/
structure Summary where
  outputOnInvalid : Bool
  rejectsInvalid : Bool
  deriving DecidableEq, Repr

def ofMetadata (effects : ProcedureBindings.EffectSummary) : Summary :=
  ⟨effects.outputOnInvalid, effects.rejectsInvalid⟩

structure Summary.Describes (summary : Summary) (valid : Bool) (events : List Effect) : Prop where
  noOutput : valid = false → summary.outputOnInvalid = false → Predicate.NoOutput events
  rejected : valid = false → summary.rejectsInvalid = true → Effect.reject ∈ events

def Summary.ofExit (possibleOutput : Bool) (exit : Context) : Summary :=
  ⟨possibleOutput, Predicate.completed exit⟩

def Summary.outputAt (summary : Summary) (path : Context) : Bool :=
  path.invalidReachable && summary.outputOnInvalid

def Summary.afterCall (summary : Summary) (path : Context) : Context :=
  {path with invalidRejected := path.invalidRejected || summary.rejectsInvalid}

/-- This judgment only constrains the fresh suffix. An unrelated caller may
already have emitted output or rejected its input before entering the block. -/
def Extension (valid possibleOutput : Bool) (before after : List Effect) : Prop :=
  ∃ fresh, after = before ++ fresh ∧
    (valid = false → possibleOutput = false → Predicate.NoOutput fresh)

theorem Extension.same (valid : Bool) (events : List Effect) :
    Extension valid false events events :=
  ⟨[], (List.append_nil _).symm, fun _ _ _ member => nomatch member⟩

theorem Extension.reject (valid : Bool) (events : List Effect) :
    Extension valid false events (events ++ [.reject]) :=
  ⟨[.reject], rfl, fun _ _ _ member => List.mem_singleton.mp member⟩

theorem Extension.output {path : Context} {valid : Bool} {length : Nat} {rejected : Bool}
    (fits : path.Allows valid length rejected) (before : List Effect) (event : Effect) :
    Extension valid path.invalidReachable before (before ++ [event]) := by
  refine ⟨[event], rfl, ?_⟩
  intro invalid unreachable
  subst valid
  exact False.elim (Bool.noConfusion (fits.2.1.symm.trans unreachable))

theorem Extension.trans {valid left right : Bool} {before middle after : List Effect}
    (first : Extension valid left before middle) (second : Extension valid right middle after) :
    Extension valid (left || right) before after := by
  obtain ⟨earlier, firstAppend, leftSafe⟩ := first
  obtain ⟨following, suffix, rightSafe⟩ := second
  refine ⟨earlier ++ following, by rw [suffix, firstAppend, List.append_assoc], ?_⟩
  intro invalid quiet
  have both : left = false ∧ right = false := by simpa using quiet
  exact Predicate.noOutput_append (leftSafe invalid both.1) (rightSafe invalid both.2)

theorem Extension.weaken {valid actual upper : Bool} {before after : List Effect}
    (ran : Extension valid actual before after) (bounded : upper = false → actual = false) :
    Extension valid upper before after := by
  obtain ⟨fresh, appended, safe⟩ := ran
  exact ⟨fresh, appended, fun invalid quiet => safe invalid (bounded quiet)⟩

theorem Extension.from_empty {valid upper : Bool} {events : List Effect}
    (ran : Extension valid upper [] events) (invalid : valid = false) (quiet : upper = false) :
    Predicate.NoOutput events := by
  obtain ⟨fresh, appended, safe⟩ := ran
  simpa only [appended, List.nil_append] using safe invalid quiet

/-- An accepted callee starts with an empty trace. Consequently the exit
rejection witness is a member of this callee's events, including for calls
from callers that already rejected. -/
theorem Summary.ofExit_describes {valid possibleOutput : Bool} {length : Nat}
    {events : List Effect} {exit : Context} (ran : Extension valid possibleOutput [] events)
    (fits : exit.Allows valid length (events.contains .reject)) :
    (ofExit possibleOutput exit).Describes valid events := by
  refine ⟨ran.from_empty, ?_⟩
  intro invalid completed
  subst valid
  have guaranteed : exit.invalidRejected = true := by
    simpa only [ofExit, Predicate.completed, fits.2.1, Bool.not_true, Bool.false_or] using completed
  exact List.contains_iff_mem.mp (Context.invalid_rejection_required fits guaranteed)

theorem Summary.call_extension {summary : Summary} {valid : Bool} {length : Nat}
    {path : Context} {before fresh : List Effect}
    (fits : path.Allows valid length (before.contains .reject))
    (describes : summary.Describes valid fresh) :
    Extension valid (summary.outputAt path) before (before ++ fresh) := by
  refine ⟨fresh, rfl, ?_⟩
  intro invalid quiet
  subst valid
  exact describes.noOutput rfl (by simpa only [outputAt, fits.2.1, Bool.true_and] using quiet)

/-- A call preserves the incoming argument and length facts. Its own
rejection and any earlier rejection both survive the return. -/
theorem Summary.afterCall_allows {summary : Summary} {valid : Bool} {length : Nat}
    {path : Context} {before fresh : List Effect}
    (fits : path.Allows valid length (before.contains .reject))
    (describes : summary.Describes valid fresh) :
    (summary.afterCall path).Allows valid length ((before ++ fresh).contains .reject) := by
  cases valid with
  | true => exact fits
  | false =>
    refine ⟨fits.1, fits.2.1, ?_⟩
    intro rejected
    change (path.invalidRejected || summary.rejectsInvalid) = true at rejected
    rw [List.contains_append, Bool.or_eq_true]
    rw [Bool.or_eq_true] at rejected
    rcases rejected with earlier | called
    · exact Or.inl (Context.invalid_rejection_required fits earlier)
    · exact Or.inr (List.contains_iff_mem.mpr (describes.rejected rfl called))

end Silver.ProcedureEffects
