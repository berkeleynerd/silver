module

public import Silver.LocalInputReply

@[expose] public section

namespace Silver.LocalInput.Runtime

/-- The actual in-out byte is available on every completed call. Only
the successful one-byte result allows the caller to inspect that value. -/
structure Raw where
  got : Int
  item : Fin 256
  deriving DecidableEq, Repr

def Raw.reply (r : Raw) : Reply :=
  if r.got = 0 then .eof else if r.got ≠ 1 then .error else .byte r.item

/-- Arguments followed by the ordinal of the next external call. This
models completed reports from the trusted LP64 binding. -/
abbrev External := Nat → Nat → Nat → Raw

def replies (os : External) : Input := fun pos => (os 0 1 pos).reply

theorem realizes (input : Input) : ∃ os, replies os = input := by
  let raw : Reply → Raw
    | .eof => ⟨0, 0⟩
    | .error => ⟨-1, 0⟩
    | .byte b => ⟨1, b⟩
  refine ⟨fun _ _ pos => raw (input pos), ?_⟩
  funext pos
  simp only [replies]
  cases input pos <;> rfl

/-- Active prefix of the Static Bytes array. The native invariant Used =
I - 1 makes writing Bytes(I) extend the observed prefix by exactly one.
The remaining ghost cells are never read. -/
structure Frame where
  line : Source := blank
  count : Nat := 0
  invalid : Bool := false
  bytes : Source := []
  deriving DecidableEq, Repr

structure Outcome where
  result : ReadResult
  stop : Option Boundary
  bytes : Source
  setter : Option Nat
  deriving DecidableEq, Repr

/-- Executable comparisons in native order. Only the LF arm takes both
its excess-length and accumulated-invalidity tests. -/
inductive Test
  | zero (n : Nat)
  | different (n : Nat)
  | item (n : Nat)
  | excess
  | invalid
  deriving DecidableEq, Repr

def Test.eval (r : Raw) (iteration : Nat) (frame : Frame) : Test → Bool
  | .zero n => decide (r.got = n)
  | .different n => decide (r.got ≠ n)
  | .item n => decide (r.item.val = n)
  | .excess => decide (iteration > width + 1)
  | .invalid => frame.invalid

inductive Status
  | constant (code : Nat)
  | atEOF (empty long partialLine : Nat)
  deriving DecidableEq, Repr

def Status.eval (iteration : Nat) : Status → Nat
  | .constant code => code
  | .atEOF empty long partialLine =>
    if iteration = 1 then empty else if iteration > width + 1 then long else partialLine

/-- The return instructions record the exact written fields. Unassigned
line and count results retain the values in the reached frame. -/
structure Return where
  status : Status
  latch : Option Mode := none
  clear : Bool := false
  assignCount : Bool := false
  setter : Option Nat := none
  deriving DecidableEq, Repr

def Return.eval (path : Return) (before : Mode) (next iteration : Nat) (frame : Frame)
    (stop : Option Boundary) : Outcome :=
  let line := if path.clear then blank else frame.line
  let count := if path.assignCount then iteration - 1 else frame.count
  let mode := path.latch.getD before
  ⟨⟨line, count, path.status.eval iteration, ⟨mode, next⟩⟩, stop, frame.bytes, path.setter⟩

structure ReadCall where
  descriptor : Nat
  count : Nat
  deriving DecidableEq, Repr

def ReadCall.eval (call : ReadCall) (os : External) (pos : Nat) : Raw :=
  os call.descriptor call.count pos

structure RecordByte where
  minimum : Nat
  maximum : Nat
  deriving DecidableEq, Repr

def RecordByte.eval (action : RecordByte) (frame : Frame) (index : Nat) (item : Fin 256) : Frame :=
  { frame with
    bytes := frame.bytes ++ [item.val]
    line := if index ≤ width then frame.line.set (index - 1) item.val else frame.line
    invalid := if ¬(action.minimum ≤ item.val ∧ item.val ≤ action.maximum) then true else frame.invalid }

/-- One selection of the executable operations and constants. The source
renderer consumes this same selection, including each early-return arm. -/
structure Body where
  ended : Return
  failed : Return
  lost : Return
  call : ReadCall
  atEOF : Test
  onError : Test
  delimiter : Test
  eofReturn : Return
  errorReturn : Return
  excess : Test
  invalid : Test
  longReturn : Return
  invalidReturn : Return
  complete : Return
  recordByte : RecordByte
  exhausted : Return

def program : Body where
  ended := {status := .constant 2}
  failed := {status := .constant 3}
  lost := {status := .constant 4}
  call := ⟨0, 1⟩
  atEOF := .zero 0
  onError := .different 1
  delimiter := .item 10
  eofReturn := {status := .atEOF 2 1 5, latch := some .eof, clear := true}
  errorReturn := {status := .constant 3, latch := some .error, clear := true, setter := some 1}
  excess := .excess
  invalid := .invalid
  longReturn := {status := .constant 1, clear := true}
  invalidReturn := {status := .constant 6, clear := true}
  complete := {status := .constant 0, assignCount := true}
  recordByte := ⟨32, 126⟩
  exhausted := {status := .constant 4, latch := some .lost, clear := true, setter := some 1}

def Body.delimited (body : Body) (raw : Raw) (i : Nat) (frame : Frame) : Return :=
  if body.excess.eval raw i frame then body.longReturn
  else if body.invalid.eval raw i frame then body.invalidReturn
  else body.complete

/-- A returning external read increments pos on every path, including
the status-only cases. The exhaustion arm does not make a lookahead call. -/
def Body.iterate (body : Body) (os : External) (pos i : Nat) (frame : Frame) : Nat → Outcome
  | 0 => body.exhausted.eval .ready pos i frame (some .limit)
  | fuel + 1 =>
    let raw := body.call.eval os pos
    if body.atEOF.eval raw i frame then body.eofReturn.eval .ready (pos + 1) i frame (some .eof)
    else if body.onError.eval raw i frame then body.errorReturn.eval .ready (pos + 1) i frame (some .error)
    else if body.delimiter.eval raw i frame then
      (body.delimited raw i frame).eval .ready (pos + 1) i frame (some .lf)
    else body.iterate os (pos + 1) (i + 1) (body.recordByte.eval frame i raw.item) fuel

def Body.execute (body : Body) (os : External) (r : Reader) : Outcome :=
  match r.mode with
  | .eof => body.ended.eval r.mode r.position 0 {} none
  | .error => body.failed.eval r.mode r.position 0 {} none
  | .lost => body.lost.eval r.mode r.position 0 {} none
  | .ready => body.iterate os r.position 1 {} attempts

end Silver.LocalInput.Runtime
