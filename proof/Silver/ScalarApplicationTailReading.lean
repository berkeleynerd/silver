module

public import Silver.ScalarApplicationTailNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ApplicationTail
open ApplicationNative ApplicationPackages ApplicationPackageBodies Predicate

set_option backward.dsimp.instances true

def Frame.enter (frame : Frame) (locals : Locals) (input : ApplicationScan) (stop : BodyStop) (required : Bool) : Locals :=
  let locals := locals.set .source "text" frame.text
  let locals := locals.set .parseContext "context" frame.context
  let locals := locals.set .appScan "input" input
  let locals := locals.set .bodyStop "stop" stop
  let locals := locals.set .truth "require_one" required
  let locals := locals.set .functions "catalog" frame.catalog.locals
  locals.set .procedures "procedure_catalog" frame.procedures

def Frame.transition (frame : Frame) (read : Reader) (stop : BodyStop) (required : Bool) :=
  Tail.reader (calls frame.catalog read) (frame.invocation stop required)

abbrev Reading (frame : Frame) (read : Reader) (stop : BodyStop) (required : Bool) :=
  Tail.Reading (calls frame.catalog read) (frame.invocation stop required)

/-- The syntax tree receives exactly its seven parameters. Any unrelated local
value in the underlying command interpreter drops out of the loop denotation. -/
theorem Frame.body_at (frame : Frame) (read : Reader) (valid : Tail.ValidBody)
    (procedures : ApplicationPackageBodies.Statements.Procedures) (fuel : Nat) (locals : Locals)
    (input : ApplicationScan) (stop : BodyStop) (required : Bool) :
    body.eval (functions frame.catalog read valid) procedures fuel (frame.enter locals input stop required) =
      tailFuel (frame.transition read stop required) fuel ⟨input, false⟩ := by
  rw [body_meaning]
  rfl

def Frame.fuel (frame : Frame) (input : ApplicationScan) := frame.text.length + 1 - input.scan.position + 1

def Frame.run (frame : Frame) (read : Reader) (input : ApplicationScan) (stop : BodyStop) (required : Bool) : ApplicationScan :=
  (tailFuel (frame.transition read stop required) (frame.fuel input) ⟨input, false⟩).getD (invalidApplication input)

theorem Frame.zero (frame : Frame) (read : Reader) (input : ApplicationScan) (stop : BodyStop) (required : Bool)
    (zero : input.scan.position = 0) : frame.run read input stop required = invalidApplication input := by
  simp only [Frame.run, Frame.fuel, tailFuel, Frame.transition, Tail.reader, tailStep, Frame.invocation, calls, zero,
    ne_self_iff_false, false_and, ↓reduceIte, true_or, Option.getD_some]

theorem Frame.at_stop (frame : Frame) (read : Reader) (input : ApplicationScan) (stop : BodyStop) (required : Bool)
    (present : input.scan.position ≠ 0) (stopped : atBodyStop frame.text input.scan.position stop = true) :
    frame.run read input stop required = if required then invalidApplication input else input := by
  cases required <;> simp [Frame.run, Frame.fuel, Frame.transition, Tail.reader, tailStep, Frame.invocation,
    calls, tailFuel, present, stopped]

theorem Frame.stalled (frame : Frame) (read : Reader) (input : ApplicationScan) (stop : BodyStop) (required : Bool)
    (present : input.scan.position ≠ 0) (active : atBodyStop frame.text input.scan.position stop = false)
    (stalled : (frame.statement read input).scan.position ≤ input.scan.position) :
    frame.run read input stop required = invalidApplication (frame.statement read input) := by
  change (read frame.text frame.context input frame.catalog frame.procedures).scan.position ≤ input.scan.position at stalled
  simp [Frame.run, Frame.fuel, Frame.transition, Tail.reader, tailStep, Frame.invocation, calls,
    tailFuel, present, active, Frame.statement, stalled]

theorem Frame.continued {frame : Frame} {read : Reader} {stop required s next}
    (continued : frame.transition read stop required s = .continued next) :
    s.value.scan.position ≠ 0 ∧ atBodyStop frame.text s.value.scan.position stop = false ∧
      s.value.scan.position < next.value.scan.position ∧ next.value = frame.statement read s.value ∧ next.seen = true := by
  obtain ⟨advance, seen, same⟩ := tailStep_progress continued
  unfold Frame.transition Tail.reader tailStep at continued
  split at continued
  · rename_i guard
    exact ⟨guard.1, by simpa only [calls, Frame.invocation, Bool.not_eq_true'] using guard.2, advance, same, seen⟩
  · split at continued <;> contradiction

/-- Strict progress plus the native statement cursor bound gives a semantic
iteration budget for every valid input, including rejected and empty bodies. -/
theorem Frame.total (frame : Frame) (read : Reader) (input : ApplicationScan) (stop : BodyStop) (required : Bool)
    {legal : ApplicationScan → Prop} (initial : legal input)
    (bounded : ∀ s, legal s → s.scan.position ≤ frame.text.length + 1)
    (preserves : ∀ s, legal s → s.scan.position ≠ 0 → atBodyStop frame.text s.scan.position stop = false →
      s.scan.position < (frame.statement read s).scan.position → legal (frame.statement read s)) :
    tailFuel (frame.transition read stop required) (frame.fuel input) ⟨input, false⟩ =
      some (frame.run read input stop required) := by
  have progress (s next : TailState) (valid : legal s.value)
      (continued : frame.transition read stop required s = .continued next) :
      legal next.value ∧ s.value.scan.position < next.value.scan.position := by
    obtain ⟨present, active, advances, same, _⟩ := Frame.continued continued
    rw [same] at advances ⊢
    exact ⟨preserves s.value valid present active advances, advances⟩
  obtain ⟨out, ran⟩ := tailFuel_total (valid := fun s => legal s.value)
    (limit := frame.text.length + 1) (fun s => bounded s.value) progress (state := ⟨input, false⟩) initial
    (fuel := frame.fuel input) (Nat.le_refl _)
  simp only [Frame.run, ran, Option.getD_some]

/-- Each scan in a reading is a result of the original statement call. This
transports the native permission flag or another invariant without rebuilding
the body or guessing its statement boundaries. -/
theorem reading_preserves {frame : Frame} {read : Reader} {stop required state items out}
    (reading : Reading frame read stop required state items out) {valid : ApplicationScan → Prop}
    (initial : valid state.value)
    (statement : ∀ before after, valid before → before.scan.position ≠ 0 →
      atBodyStop frame.text before.scan.position stop = false → frame.statement read before = after →
      before.scan.position < after.scan.position → valid after) : valid out := by
  induction reading with
  | done => exact initial
  | cons current next present active scanned advances _ ih =>
    exact ih (statement current.value next initial present active scanned advances)

/-- A nonzero return alone recovers the exact sequence and its untouched
terminator. Required bodies advance past at least one original statement. -/
theorem Frame.original (frame : Frame) (read : Reader) (input : ApplicationScan) (stop : BodyStop) (required : Bool)
    {out : ApplicationScan} (ran : frame.run read input stop required = out) (positive : out.scan.position ≠ 0) :
    (∃ items, Reading frame read stop required ⟨input, false⟩ items out ∧ (required = true → items ≠ [])) ∧
      atBodyStop frame.text out.scan.position stop = true ∧ input.scan.position ≤ out.scan.position ∧
      (required = true → input.scan.position < out.scan.position) := by
  unfold Frame.run at ran
  cases execution : tailFuel (frame.transition read stop required) (frame.fuel input) ⟨input, false⟩ with
  | none =>
    rw [execution] at ran
    cases ran
    exact False.elim (positive rfl)
  | some value =>
    rw [execution] at ran
    change value = out at ran
    subst out
    obtain ⟨scans, original, _⟩ := Tail.tailFuel_reading execution positive
    obtain ⟨advance, stopped, requiredAdvance⟩ := tailExecution_accepted (tailFuel_sound execution) positive
    exact ⟨⟨scans, original, fun req => Tail.reading_nonempty original req rfl⟩, stopped, advance, fun req => requiredAdvance req rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ApplicationTail
