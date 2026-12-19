module

public import Silver.LocalInputRuntime

@[expose] public section

namespace Silver.LocalInput.Runtime

/-- The part of the record visible at the next iteration. Oversize data
continues to populate the ghost prefix. On that path the wrapper clears
the application line before every possible return. -/
structure Accumulated (frame : Frame) (bytes : Source) : Prop where
  observed : frame.bytes = bytes
  zero : frame.count = 0
  malformed : frame.invalid = !bytes.all Output.printable
  line : bytes.length ≤ width → frame.line = pad bytes

theorem initial : Accumulated {} [] := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem extend_pad (bytes : Source) (b : Nat) (space : bytes.length + 1 ≤ width) :
    (pad bytes).set bytes.length b = pad (bytes ++ [b]) := by
  unfold pad
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.length_append, List.length_singleton]
  rw [show width - bytes.length = width - (bytes.length + 1) + 1 by omega]
  simp [List.replicate_succ]

theorem Accumulated.record {frame : Frame} {bytes : Source} (accumulated : Accumulated frame bytes)
    (item : Fin 256) :
    Accumulated (program.recordByte.eval frame (bytes.length + 1) item) (bytes ++ [item.val]) := by
  refine ⟨congrArg (· ++ [item.val]) accumulated.observed, accumulated.zero, ?_, ?_⟩
  · simp only [RecordByte.eval, program, accumulated.malformed, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Output.printable]
    by_cases ok : 32 ≤ item.val ∧ item.val ≤ 126 <;> simp [ok]
  · intro size
    simp only [List.length_append, List.length_singleton] at size
    simp only [RecordByte.eval, size, ↓reduceIte, Nat.add_sub_cancel,
      accumulated.line (Nat.le_of_succ_le size)]
    exact extend_pad bytes item.val size

def onDelimiter (next i : Nat) (frame : Frame) : Outcome :=
  let action := if i > width + 1 then program.longReturn
    else if frame.invalid then program.invalidReturn else program.complete
  action.eval .ready next i frame (some .lf)

/-- The C result is inspected before Item. This equation follows from the
selected descriptor, byte count, status tests and LF test in the loop body. -/
theorem attempt (os : External) (pos i : Nat) (frame : Frame) (fuel : Nat) :
    program.iterate os pos i frame (fuel + 1) =
      match replies os pos with
      | .eof => program.eofReturn.eval .ready (pos + 1) i frame (some .eof)
      | .error => program.errorReturn.eval .ready (pos + 1) i frame (some .error)
      | .byte b =>
        if b.val = 10 then onDelimiter (pos + 1) i frame
        else program.iterate os (pos + 1) (i + 1) (program.recordByte.eval frame i b) fuel := by
  rw [Body.iterate]
  by_cases zero : (os 0 1 pos).got = 0 <;> by_cases one : (os 0 1 pos).got = 1 <;>
    simp [program, Test.eval, ReadCall.eval, replies, Raw.reply, Body.delimited, onDelimiter, zero, one]
  by_cases lf : (os 0 1 pos).item.val = 10 <;> simp [lf]
  by_cases long : width + 1 < i <;> simp [long]
  by_cases invalid : frame.invalid = true <;> simp [invalid]

def expected (start : Nat) (s : Segment) : Outcome :=
  ⟨finish start s, some s.boundary, s.bytes,
    if s.boundary = .error ∨ s.boundary = .limit then some 1 else none⟩

def extend (bytes : Source) (s : Segment) : Segment := ⟨bytes ++ s.bytes, s.boundary⟩

theorem exhausted {bytes frame} (base : Nat) (acc : Accumulated frame bytes) :
    program.exhausted.eval .ready (base + bytes.length) (bytes.length + 1) frame (some .limit) =
      expected base (extend bytes ⟨[], .limit⟩) := by
  simp [Return.eval, program, Status.eval, acc.zero, acc.observed, expected, extend, finish, Segment.code,
    Boundary.mode, Segment.used]

theorem at_error {bytes frame} (base : Nat) (acc : Accumulated frame bytes) :
    program.errorReturn.eval .ready (base + bytes.length + 1) (bytes.length + 1) frame (some .error) =
      expected base (extend bytes ⟨[], .error⟩) := by
  simp [Return.eval, program, Status.eval, acc.zero, acc.observed, expected, extend, finish, Segment.code,
    Boundary.mode, Segment.used, Nat.add_assoc]

theorem at_eof {bytes frame} (base : Nat) (acc : Accumulated frame bytes) :
    program.eofReturn.eval .ready (base + bytes.length + 1) (bytes.length + 1) frame (some .eof) =
      expected base (extend bytes ⟨[], .eof⟩) := by
  by_cases empty : bytes.length = 0 <;> by_cases long : width < bytes.length <;>
    simp [Return.eval, program, Status.eval, acc.zero, acc.observed, expected, extend, finish, Segment.code,
      Boundary.mode, Segment.used, Nat.add_assoc, empty, long]

theorem at_delimiter {bytes frame} (base : Nat) (acc : Accumulated frame bytes) :
    onDelimiter (base + bytes.length + 1) (bytes.length + 1) frame =
      expected base (extend bytes ⟨[], .lf⟩) := by
  by_cases long : width < bytes.length
  · simp [onDelimiter, Return.eval, program, Status.eval, acc.zero, acc.observed, expected, extend,
      finish, Segment.code, Boundary.mode, Segment.used, Nat.add_assoc, long]
  · have line := acc.line (Nat.le_of_not_lt long)
    cases valid : bytes.all Output.printable <;>
      simp [onDelimiter, Return.eval, program, Status.eval, acc.zero, acc.observed, expected, extend, line,
        acc.malformed, finish, Segment.code, Boundary.mode, Segment.used, Nat.add_assoc, long, valid]

/-- The invariant accumulates the exact prefix, including bytes discarded
after the buffer fills. It is independent of future input and covers an LF,
EOF or error on the very last allowed attempt. -/
theorem iterate_observed {os : External} {pos fuel : Nat} {s : Segment}
    (observed : Observed (replies os) pos fuel s) (base : Nat) (prior : Source) (frame : Frame)
    (atPos : pos = base + prior.length) (acc : Accumulated frame prior) :
    program.iterate os pos (prior.length + 1) frame fuel = expected base (extend prior s) := by
  induction observed generalizing prior frame with
  | limit => rw [atPos]; exact exhausted base acc
  | eof reply =>
    rw [attempt, reply]
    rw [atPos]
    exact at_eof base acc
  | error reply =>
    rw [attempt, reply]
    rw [atPos]
    exact at_error base acc
  | lf reply lf =>
    rw [attempt, reply]
    simp only [lf, ↓reduceIte, atPos]
    exact at_delimiter base acc
  | @data p n b seg reply other _ ih =>
    rw [attempt, reply]
    simp only [other, ↓reduceIte]
    have later := ih (prior ++ [b.val]) _ (by simp [atPos, Nat.add_assoc]) (acc.record b)
    simpa only [List.length_append, List.length_singleton, extend, Segment.prepend,
      List.append_assoc, List.singleton_append] using later

theorem execute_ready (os : External) (pos : Nat) :
    program.execute os ⟨.ready, pos⟩ = expected pos (scan (replies os) pos attempts) := by
  have reached := iterate_observed (scan_observed (replies os) pos attempts) pos [] {} rfl initial
  simp only [extend, List.nil_append] at reached
  exact reached

/-- Evidence for the Static prefix and stopping reason, alongside the
actual result fields and executable call to Set_Exit_Status. -/
structure Refines (input : Input) (r : Reader) (out : Outcome) : Prop where
  call : ReadAt input r out.result
  setter : out.setter = if out.result.failure r = 1 then some 1 else none
  recorded : match out.stop with
    | none => r.mode ≠ .ready ∧ out.bytes = []
    | some kind => r.mode = .ready ∧
        Observed input r.position attempts ⟨out.bytes, kind⟩ ∧
        out.result = finish r.position ⟨out.bytes, kind⟩

theorem expected_setter (pos : Nat) (s : Segment) :
    (expected pos s).setter = if (finish pos s).failure ⟨.ready, pos⟩ = 1 then some 1 else none := by
  cases h : s.boundary <;> simp [expected, ReadResult.failure, finish_status, Segment.code, h]
  all_goals split
  all_goals first | decide | split <;> decide

theorem execute_latched (os : External) (r : Reader) (latched : r.mode ≠ .ready) :
    program.execute os r = ⟨⟨blank, 0, r.mode.latched, r⟩, none, [], none⟩ := by
  obtain ⟨mode, pos⟩ := r
  cases mode <;> first | contradiction | rfl

theorem program_refines (os : External) (r : Reader) : Refines (replies os) r (program.execute os r) := by
  by_cases ready : r.mode = .ready
  · obtain ⟨mode, pos⟩ := r
    change mode = .ready at ready
    subst mode
    rw [execute_ready]
    have observed := scan_observed (replies os) pos attempts
    exact ⟨.ready rfl observed, expected_setter _ _, ⟨rfl, observed, rfl⟩⟩
  · rw [execute_latched os r ready]
    exact ⟨.terminal ready, by simp [ReadResult.failure, ready], ⟨ready, rfl⟩⟩

theorem result_eq (os : External) (r : Reader) :
    (program.execute os r).result = readLine (replies os) r :=
  (program_refines os r).call.unique.symm

end Silver.LocalInput.Runtime
