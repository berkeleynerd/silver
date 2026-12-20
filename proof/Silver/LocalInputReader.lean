module

public import Silver.OutputLiteral

@[expose] public section

namespace Silver.LocalInput

def width : Nat := 64
def attempts : Nat := 112

/-- One completed external call. An absent reply may block the application.
A total function permits arbitrary replies, including bytes after an EOF. -/
inductive Reply
  | byte (value : Fin 256)
  | eof
  | error
  deriving DecidableEq, Repr

abbrev Input := Nat → Reply

inductive Mode
  | ready | eof | error | lost
  deriving DecidableEq, Repr

structure Reader where
  mode : Mode := .ready
  position : Nat := 0
  deriving DecidableEq, Repr

inductive Boundary
  | lf | eof | error | limit
  deriving DecidableEq, Repr

/-- The bytes preceding the first delimiter or failed attempt. Discarded
bytes still contribute to stream consumption. -/
structure Segment where
  bytes : Source
  boundary : Boundary
  deriving DecidableEq, Repr

def Segment.used (s : Segment) : Nat :=
  s.bytes.length + if s.boundary = .limit then 0 else 1

def Segment.prepend (b : Fin 256) (s : Segment) : Segment :=
  ⟨b.val :: s.bytes, s.boundary⟩

def scan (input : Input) (position : Nat) : Nat → Segment
  | 0 => ⟨[], .limit⟩
  | fuel + 1 =>
    match input position with
    | .eof => ⟨[], .eof⟩
    | .error => ⟨[], .error⟩
    | .byte b =>
      if b.val = 10 then ⟨[], .lf⟩
      else (scan input (position + 1) fuel).prepend b

/-- First-terminator specification. The sole rule that can pass an external
reply is an ordinary byte other than LF. Each such rule advances exactly once. -/
inductive Observed (input : Input) : Nat → Nat → Segment → Prop
  | limit (pos) : Observed input pos 0 ⟨[], .limit⟩
  | eof {pos fuel} (atEnd : input pos = .eof) :
      Observed input pos (fuel + 1) ⟨[], .eof⟩
  | error {pos fuel} (failed : input pos = .error) :
      Observed input pos (fuel + 1) ⟨[], .error⟩
  | lf {pos fuel b} (reply : input pos = .byte b) (lf : b.val = 10) :
      Observed input pos (fuel + 1) ⟨[], .lf⟩
  | data {pos fuel b s} (reply : input pos = .byte b) (other : b.val ≠ 10)
      (tail : Observed input (pos + 1) fuel s) :
      Observed input pos (fuel + 1) (s.prepend b)

theorem scan_observed (input : Input) (pos fuel : Nat) :
    Observed input pos fuel (scan input pos fuel) := by
  induction fuel generalizing pos with
  | zero => exact .limit _
  | succ n ih =>
    rw [scan]
    cases reply : input pos with
    | eof => exact .eof reply
    | error => exact .error reply
    | byte b =>
      by_cases lf : b.val = 10
      · simp only [lf, ↓reduceIte]
        exact .lf reply lf
      · simp only [lf, ↓reduceIte]
        exact .data reply lf (ih _)

variable {input : Input} {pos fuel : Nat} {s : Segment}

theorem Observed.exact (observed : Observed input pos fuel s) :
    scan input pos fuel = s := by
  induction observed with
  | limit => rfl
  | eof h | error h => simp [scan, h]
  | lf reply lf => simp [scan, reply, lf]
  | data reply other _ ih => simp [scan, reply, other, ih]

theorem Observed.budget (observed : Observed input pos fuel s) :
    s.used ≤ fuel ∧ (0 < fuel → 0 < s.used) ∧ (s.boundary = .limit → s.used = fuel) := by
  induction observed with
  | limit | eof | error | lf => simp [Segment.used]
  | @data p f b seg _ _ _ ih =>
    have used : (seg.prepend b).used = seg.used + 1 := by
      exact Nat.add_right_comm seg.bytes.length 1 (if seg.boundary = .limit then 0 else 1)
    rw [used]
    exact ⟨Nat.succ_le_succ ih.1, fun _ => Nat.zero_lt_succ _, fun limit => congrArg Nat.succ (ih.2.2 limit)⟩

/-- All recorded payload bytes are the exact consecutive replies. -/
theorem Observed.payload (observed : Observed input pos fuel s) :
    ∀ i byte, s.bytes[i]? = some byte →
      ∃ b : Fin 256, input (pos + i) = .byte b ∧ b.val = byte ∧ byte ≠ 10 := by
  induction observed with
  | limit | eof | error | lf => simp
  | @data p f b seg reply other _ ih =>
    intro i byte found
    cases i with
    | zero =>
      simp only [Segment.prepend, List.getElem?_cons_zero, Option.some.injEq] at found
      subst byte
      exact ⟨b, reply, rfl, other⟩
    | succ i =>
      rw [show p + (i + 1) = p + 1 + i by omega]
      exact ih i byte (by simpa only [Segment.prepend, List.getElem?_cons_succ] using found)

/-- If the budget expires, there is no extra lookahead. Otherwise the
reply immediately following the recorded payload is the stopping reply. -/
theorem Observed.stop (observed : Observed input pos fuel s) :
    match s.boundary with
    | .lf => input (pos + s.bytes.length) = .byte 10
    | .eof => input (pos + s.bytes.length) = .eof
    | .error => input (pos + s.bytes.length) = .error
    | .limit => s.bytes.length = fuel := by
  induction observed with
  | limit => rfl
  | eof reply | error reply => exact reply
  | lf reply lf =>
    have eq : _ = (10 : Fin 256) := Fin.ext lf
    exact eq ▸ reply
  | @data p f b seg _ _ _ ih =>
    simp only [Segment.prepend, List.length_cons, show p + (seg.bytes.length + 1) = p + 1 + seg.bytes.length by omega]
    cases kind : seg.boundary <;> simp only [kind] at ih ⊢
    all_goals first | exact ih | exact congrArg Nat.succ ih

def Boundary.mode : Boundary → Mode
  | .lf => .ready
  | .eof => .eof
  | .error => .error
  | .limit => .lost

def Segment.code (seg : Segment) : Nat :=
  match seg.boundary with
  | .lf =>
    if width < seg.bytes.length then 1
    else if seg.bytes.all Output.printable then 0 else 6
  | .eof =>
    if seg.bytes.length = 0 then 2
    else if width < seg.bytes.length then 1 else 5
  | .error => 3
  | .limit => 4

def blank : Source := List.replicate width 32

def pad (bytes : Source) : Source := bytes ++ List.replicate (width - bytes.length) 32

structure ReadResult where
  line : Source
  count : Nat
  status : Nat
  next : Reader
  deriving DecidableEq, Repr

def finish (position : Nat) (seg : Segment) : ReadResult :=
  let next : Reader := ⟨seg.boundary.mode, position + seg.used⟩
  if seg.code = 0 then ⟨pad seg.bytes, seg.bytes.length, 0, next⟩
  else ⟨blank, 0, seg.code, next⟩

def Mode.latched : Mode → Nat
  | .ready => 0
  | .eof => 2
  | .error => 3
  | .lost => 4

def readLine (stream : Input) (reader : Reader) : ReadResult :=
  if reader.mode = .ready then finish reader.position (scan stream reader.position attempts)
  else ⟨blank, 0, reader.mode.latched, reader⟩

/-- Only a new error or loss of framing calls the exit setter. -/
def ReadResult.failure (r : ReadResult) (before : Reader) : Nat :=
  if before.mode = .ready ∧ (r.status = 3 ∨ r.status = 4) then 1 else 0

theorem Segment.success (seg : Segment) :
    seg.code = 0 ↔ seg.boundary = .lf ∧ seg.bytes.length ≤ width ∧
      ∀ b ∈ seg.bytes, Output.printable b = true := by
  cases h : seg.boundary <;> simp only [Segment.code, h]
  · by_cases long : width < seg.bytes.length
    · simp [long, Nat.not_le.mpr long]
    · simp [long, Nat.le_of_not_lt long, List.all_eq_true]
  · split
    · simp
    · split <;> simp
  · simp
  · simp

theorem finish_status (position : Nat) (seg : Segment) : (finish position seg).status = seg.code := by
  unfold finish
  split <;> simp_all

theorem finish_next (position : Nat) (seg : Segment) :
    (finish position seg).next = ⟨seg.boundary.mode, position + seg.used⟩ := by
  unfold finish
  split <;> rfl

theorem read_latched (stream : Input) (reader : Reader) (terminal : reader.mode ≠ .ready) :
    readLine stream reader = ⟨blank, 0, reader.mode.latched, reader⟩ := by
  exact ite_eq_right terminal

/-- The external trace is cut at the first terminator or precisely the
attempt bound. Latched outcomes do not advance the stream at all. -/
inductive ReadAt (stream : Input) (r : Reader) : ReadResult → Prop
  | terminal (latched : r.mode ≠ .ready) :
      ReadAt stream r ⟨blank, 0, r.mode.latched, r⟩
  | ready {seg} (openStream : r.mode = .ready)
      (observed : Observed stream r.position attempts seg) :
      ReadAt stream r (finish r.position seg)

theorem read_specified (stream : Input) (r : Reader) : ReadAt stream r (readLine stream r) := by
  unfold readLine
  split
  · exact .ready ‹_› (scan_observed _ _ _)
  · exact .terminal ‹_›

theorem ReadAt.unique {r : Reader} {result} (atSite : ReadAt input r result) :
    readLine input r = result := by
  cases atSite with
  | terminal latched => exact read_latched _ _ latched
  | ready ready observed => rw [readLine, ite_eq_left ready, observed.exact]

end Silver.LocalInput
