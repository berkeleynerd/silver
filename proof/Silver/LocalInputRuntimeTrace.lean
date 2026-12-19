module

public import Silver.LocalInputRuntimeTransition
public import Silver.LocalInputAssurance

@[expose] public section

namespace Silver.LocalInput.Runtime
open Output.Runtime (ProcessResult)

def readEffect (out : Outcome) : ProcessResult := ⟨out.setter.getD 0, []⟩

theorem read_effect (os : External) (before : Reader) {reply}
    (actual : (program.execute os before).result = reply) :
    readEffect (program.execute os before) = (Event.read before reply).result := by
  subst reply
  unfold readEffect
  rw [(program_refines os before).setter]
  simp only [Event.result, ReadResult.failure]
  split <;> rfl

/-- Calls to the two source-rendered runtime bodies in application order.
The contribution of each input call comes from its actual status setter.
A returning output is recorded before control enters the continuation. -/
inductive Returned (os : External) (output : Sequence.OutputEnvironments) :
    Cursor → List Event → Cursor → ProcessResult → Prop
  | nil (c) : Returned os output c [] c ⟨0, []⟩
  | read {c : Cursor} {reply rest final result}
      (actual : (program.execute os c.reader).result = reply)
      (tail : Returned os output {c with reader := reply.next} rest final result) :
      Returned os output c (.read c.reader reply :: rest) final
        (Sequence.combineResults (readEffect (program.execute os c.reader)) result)
  | putLine {c : Cursor} {bytes rest final result}
      (valid : (Sequence.Effect.output bytes).Valid)
      (tail : Returned os output {c with ordinal := c.ordinal + 1} rest final result) :
      Returned os output c (.putLine bytes (writeResult ⟨replies os, output⟩ c.ordinal bytes) :: rest)
        final (Sequence.combineResults (writeResult ⟨replies os, output⟩ c.ordinal bytes) result)

/-- Exact correspondence in both directions, including the input cursor,
the output ordinal, all event payloads and the final process result. -/
theorem returned_iff {os : External} {output : Sequence.OutputEnvironments} {c final events result} :
    Returned os output c events final result ↔
      Trace ⟨replies os, output⟩ c events final ∧ process events = result := by
  constructor
  · intro calls
    induction calls with
    | nil => exact ⟨.nil _, rfl⟩
    | @read start reply rest last following actual tail ih =>
      have site := (program_refines os start.reader).call
      rw [actual] at site
      exact ⟨.read site ih.1, by rw [process, ih.2, read_effect os _ actual]⟩
    | putLine valid _ ih =>
      exact ⟨.putLine valid ih.1, by rw [process, ih.2]; rfl⟩
  · rintro ⟨ordered, rfl⟩
    induction ordered with
    | nil => exact .nil _
    | @read start reply rest last site tail ih =>
      have actual := (result_eq os start.reader).trans site.unique
      rw [process, ← read_effect os _ actual]
      exact .read actual ih
    | putLine valid _ ih => exact .putLine valid ih

end Silver.LocalInput.Runtime
