module

public import Silver.LocalInputProgram

@[expose] public section

namespace Silver.LocalInput
open Output.Runtime (ProcessResult)

structure Environment where
  input : Input
  output : Sequence.OutputEnvironments

def Environment.Healthy (env : Environment) : Prop :=
  ∀ ordinal, Output.Runtime.Healthy (env.output ordinal)

structure Cursor where
  reader : Reader := {}
  ordinal : Nat := 0
  deriving DecidableEq, Repr

/-- One event per returning application call, including a read that observes
a latch without making another external call. The ordinal counts outputs only. -/
inductive Event
  | read (before : Reader) (reply : ReadResult)
  | putLine (bytes : Source) (reply : ProcessResult)
  deriving DecidableEq, Repr

def Event.result : Event → ProcessResult
  | .read before reply => ⟨reply.failure before, []⟩
  | .putLine _ reply => reply

def process : List Event → ProcessResult
  | [] => ⟨0, []⟩
  | event :: rest => Sequence.combineResults event.result (process rest)

def outputs : List Event → List Sequence.Effect
  | [] => []
  | .read _ _ :: rest => outputs rest
  | .putLine bytes _ :: rest => .output bytes :: outputs rest

def inputFailure : List Event → Nat
  | [] => 0
  | .read before reply :: rest => max (reply.failure before) (inputFailure rest)
  | .putLine _ _ :: rest => inputFailure rest

def writeResult (env : Environment) (ordinal : Nat) (bytes : Source) : ProcessResult :=
  (Sequence.Effect.output bytes).execute (env.output ordinal)

/-- The reader and output cursor are threaded in source order. Every
application call has returned before its continuation begins. -/
inductive Trace (env : Environment) : Cursor → List Event → Cursor → Prop
  | nil (c) : Trace env c [] c
  | read {c : Cursor} {reply rest final} (site : ReadAt env.input c.reader reply)
      (tail : Trace env {c with reader := reply.next} rest final) :
      Trace env c (.read c.reader reply :: rest) final
  | putLine {c : Cursor} {bytes rest final} (valid : (Sequence.Effect.output bytes).Valid)
      (tail : Trace env {c with ordinal := c.ordinal + 1} rest final) :
      Trace env c (.putLine bytes (writeResult env c.ordinal bytes) :: rest) final

variable {env : Environment} {start middle final : Cursor} {events suffix : List Event}

theorem Trace.append (first : Trace env start events middle) (rest : Trace env middle suffix final) :
    Trace env start (events ++ suffix) final := by
  induction first with
  | nil => exact rest
  | read site _ ih => exact .read site (ih rest)
  | putLine valid _ ih => exact .putLine valid (ih rest)

theorem Trace.split (whole : Trace env start (events ++ suffix) final) :
    ∃ middle, Trace env start events middle ∧ Trace env middle suffix final := by
  induction events generalizing start with
  | nil => exact ⟨start, .nil _, whole⟩
  | cons event events ih =>
    rw [List.cons_append] at whole
    cases whole with
    | read site tail =>
      obtain ⟨m, prefixTrace, later⟩ := ih tail
      exact ⟨m, .read site prefixTrace, later⟩
    | putLine valid tail =>
      obtain ⟨m, prefixTrace, later⟩ := ih tail
      exact ⟨m, .putLine valid prefixTrace, later⟩

theorem Trace.terminal (trace : Trace env start events final) (latched : start.reader.mode ≠ .ready) :
    final.reader = start.reader ∧
      ∀ before reply, Event.read before reply ∈ events →
        before = start.reader ∧ reply = ⟨blank, 0, start.reader.mode.latched, start.reader⟩ := by
  induction trace with
  | nil => exact ⟨rfl, by simp⟩
  | putLine _ _ ih =>
    obtain ⟨same, calls⟩ := ih latched
    exact ⟨same, fun before reply hit => calls before reply (by simpa using hit)⟩
  | @read c reply rest final site tail ih =>
    have result := site.unique.symm.trans (read_latched _ _ latched)
    subst reply
    obtain ⟨same, calls⟩ := ih latched
    refine ⟨same, ?_⟩
    intro before result hit
    rcases List.mem_cons.mp hit with eq | later
    · cases eq
      exact ⟨rfl, rfl⟩
    · exact calls _ _ later

theorem Trace.consumption (trace : Trace env start events final) :
    start.reader.position ≤ final.reader.position ∧
    final.reader.position ≤ start.reader.position + events.length * attempts ∧
    final.ordinal = start.ordinal + (outputs events).length := by
  induction trace with
  | nil => simp [outputs]
  | @read c reply rest final site tail ih =>
    have bounds := site.consumption
    simp only [List.length_cons, Nat.succ_mul, outputs] at ih ⊢
    omega
  | putLine _ _ ih =>
    simp only [List.length_cons, Nat.succ_mul, outputs] at ih ⊢
    omega

theorem Trace.outputs_valid (trace : Trace env start events final) :
    Sequence.EffectsValid (outputs events) := by
  induction trace with
  | nil => simp [outputs, Sequence.EffectsValid]
  | read _ _ ih => exact ih
  | putLine valid _ ih =>
    intro effect found
    rcases List.mem_cons.mp found with rfl | later
    · exact valid
    · exact ih effect later

theorem process_append (first rest : List Event) :
    process (first ++ rest) = Sequence.combineResults (process first) (process rest) := by
  induction first with
  | nil => simp [process, Sequence.combineResults]
  | cons event events ih => simp only [List.cons_append, process, ih, Sequence.combineResults_assoc]

/-- Retaining each accepted prefix separately allows success after a failed
output. Input failure contributes status but no output bytes. -/
theorem Trace.projection (trace : Trace env start events final) :
    process events = Sequence.combineResults ⟨inputFailure events, []⟩
      (Sequence.executeEffects env.output start.ordinal (outputs events)) := by
  induction trace with
  | nil => rfl
  | read _ _ ih =>
    simp only [process, Event.result, inputFailure, outputs, ih, Sequence.combineResults,
      List.nil_append, Nat.max_assoc]
  | putLine _ _ ih =>
    simp only [process, Event.result, inputFailure, outputs, ih, Sequence.combineResults,
      List.nil_append, Sequence.executeEffects, writeResult, Nat.max_left_comm]

theorem inputFailure_bound (events : List Event) : inputFailure events ≤ 1 := by
  induction events with
  | nil => exact Nat.zero_le _
  | cons event rest ih =>
    cases event with
    | putLine => exact ih
    | read =>
      exact Nat.max_le.mpr ⟨by unfold ReadResult.failure; split <;> decide, ih⟩

theorem Trace.result_bounds (trace : Trace env start events final) :
    (process events).status ≤ 1 ∧
      (process events).accepted.length ≤ Sequence.outputCount (outputs events) * (maxSourceLength + 1) := by
  rw [trace.projection]
  exact ⟨Nat.max_le.mpr ⟨inputFailure_bound _, (Sequence.trace_outcome_bound
    (Sequence.effects_execution_specified env.output start.ordinal (outputs events))).1⟩,
    Sequence.accepted_effects_bound _ _ trace.outputs_valid⟩

theorem Trace.failure_sticky (whole : Trace env start (events ++ suffix) final)
    (failed : (process events).status = 1) :
    (process (events ++ suffix)).status = 1 := by
  have upper := whole.result_bounds.1
  rw [process_append] at upper ⊢
  simp only [Sequence.combineResults, failed] at upper ⊢
  omega

theorem Trace.healthy (trace : Trace env start events final) (healthy : env.Healthy) :
    process events = ⟨inputFailure events, Sequence.intendedEffectBytes (outputs events)⟩ := by
  rw [trace.projection, Sequence.healthy_effects _ healthy _ trace.outputs_valid]
  have zero : Sequence.expectedEffectStatus (outputs events) = 0 := by
    clear trace
    induction events with
    | nil => rfl
    | cons event rest ih =>
      cases event <;> simp [outputs, Sequence.expectedEffectStatus, Sequence.Effect.expectedStatus, ih]
  simp [zero, Sequence.combineResults]

end Silver.LocalInput
