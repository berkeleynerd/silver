module

public import Silver.LocalInputSafety

@[expose] public section

namespace Silver.LocalInput

variable {env : Environment} {start final : Cursor} {events front rest : List Event}

/-- The read was actually issued at its recorded cursor. Every subsequent
read is constrained by its new mode, including after other statements. -/
theorem Trace.at_read {before : Reader} {reply : ReadResult}
    (whole : Trace env start (front ++ .read before reply :: rest) final) :
    ReadAt env.input before reply ∧
      (reply.next.mode ≠ .ready → final.reader = reply.next ∧
        ∀ next result, Event.read next result ∈ rest →
          next = reply.next ∧ result = ⟨blank, 0, reply.next.mode.latched, reply.next⟩) := by
  obtain ⟨_, _, following⟩ := whole.split
  cases following with
  | read site tail => exact ⟨site, tail.terminal⟩

theorem Trace.at_output {bytes : Source} {result : Output.Runtime.ProcessResult}
    (whole : Trace env start (front ++ .putLine bytes result :: rest) final) :
    (Sequence.Effect.output bytes).Valid ∧
      (Sequence.Effect.output bytes).Outcome
        (env.output (start.ordinal + (outputs front).length)) result := by
  obtain ⟨_, prior, following⟩ := whole.split
  cases following with
  | putLine valid tail =>
    rw [← prior.consumption.2.2]
    exact ⟨valid, Sequence.effect_execution_specified _ _⟩

theorem Trace.event_failure {event : Event}
    (whole : Trace env start (front ++ event :: rest) final)
    (failed : event.result.status = 1) :
    (process (front ++ event :: rest)).status = 1 := by
  have upper := whole.result_bounds.1
  rw [process_append, process] at upper ⊢
  simp only [Sequence.combineResults, failed] at upper ⊢
  omega

theorem Trace.input_failure {before : Reader} {reply : ReadResult}
    (whole : Trace env start (front ++ .read before reply :: rest) final)
    (ready : before.mode = .ready) (failed : reply.status = 3 ∨ reply.status = 4) :
    (process (front ++ .read before reply :: rest)).status = 1 :=
  whole.event_failure (ite_eq_left ⟨ready, failed⟩)

/-- This is the typed execution endpoint. The source reading must separately
identify this program, including each call's resolved objects and each branch.
The native tool contract is separate from mathematical termination. -/
structure Assurance (p : Program) (env : Environment) : Prop where
  initial : Fits p.scope p.initial
  checked : p.checked env = some (p.run env)
  final : Fits p.scope (p.run env).store
  trace : Trace env {} (p.run env).events (p.run env).cursor
  bounded : (p.run env).steps ≤ p.body.bound ∧
    (p.run env).events.length ≤ (p.run env).steps ∧
    (p.run env).cursor.reader.position ≤ p.body.bound * attempts
  output : Sequence.TraceOutcome env.output 0 (outputs (p.run env).events)
    (Sequence.executeEffects env.output 0 (outputs (p.run env).events))
  observed : p.observe env = Sequence.combineResults ⟨inputFailure (p.run env).events, []⟩
    (Sequence.executeEffects env.output 0 (outputs (p.run env).events))
  healthy : env.Healthy →
    p.observe env = ⟨inputFailure (p.run env).events, Sequence.intendedEffectBytes (outputs (p.run env).events)⟩
  fragment : Fragment p.checks
  discharge : (∀ check ∈ p.checks, check.Valid) ∧ Semantics.discharge (obligations p.checks) = true ∧
    ∃ steps, steps ≤ (obligations p.checks).length + 1 ∧
      Semantics.DischargeSteps (obligations p.checks) true steps

theorem Program.assured {p : Program} (valid : p.Valid) (env : Environment) : Assurance p env := by
  have sound := Block.sound (s := {store := p.initial}) valid.body valid.initial env
  obtain ⟨fresh, eqn, recorded, size⟩ := sound.progress.extension
  change (p.run env).events = [] ++ fresh at eqn
  change Trace env {} fresh (p.run env).cursor at recorded
  change 0 + fresh.length ≤ (p.run env).steps at size
  rw [List.nil_append] at eqn
  rw [Nat.zero_add] at size
  subst fresh
  have bound : (p.run env).steps ≤ p.body.bound := by
    simpa only [Program.run, Nat.zero_add] using sound.progress.cost
  have consumed : (p.run env).cursor.reader.position ≤ (p.run env).events.length * attempts := by
    simpa only [Nat.zero_add] using recorded.consumption.2.1
  have fragment := Program.fragment valid
  exact ⟨valid.initial, sound.agreement, sound.fits, recorded,
    ⟨bound, size, Nat.le_trans consumed (Nat.mul_le_mul_right attempts (Nat.le_trans size bound))⟩,
    Sequence.effects_execution_specified _ _ _, recorded.projection, recorded.healthy, fragment, fragment.automatic⟩

end Silver.LocalInput
