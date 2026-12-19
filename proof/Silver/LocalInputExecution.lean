module

public import Silver.LocalInputChecks
public import Silver.LocalInputTrace

@[expose] public section

namespace Silver.LocalInput

/-- One control step per statement and one per iteration entry. The step
count is mathematical. There is no application counter and no unrolling. -/
structure State where
  store : Store
  cursor : Cursor := {}
  events : List Event := []
  steps : Nat := 0

def State.step (s : State) : State := {s with steps := s.steps + 1}

def State.update (s : State) (id : Nat) (value : Value) : State :=
  {s with store := write s.store id value}

def State.read (s : State) (env : Environment) (line count status : Nat) : State :=
  let r := readLine env.input s.cursor.reader
  {s.step with
    store := copyBack s.store line count status r
    cursor := {s.cursor with reader := r.next}
    events := s.events ++ [.read s.cursor.reader r]}

def State.putLine (s : State) (env : Environment) (bytes : Source) : State :=
  {s.step with
    cursor := {s.cursor with ordinal := s.cursor.ordinal + 1}
    events := s.events ++ [.putLine bytes (writeResult env s.cursor.ordinal bytes)]}

/-- Both bounds are captured before folding. On return from each iteration
only the scoped index slot is restored. -/
def iterations (index : Nat) (body : State → State) (s : State) : List Int → State
  | [] => s
  | value :: rest =>
    let entered := s.step.update index (.integer value.toNat)
    let next := (body entered).update index (s.store index)
    iterations index body next rest

def Block.run (env : Environment) (s : State) : Block → State
  | .done => s
  | .skip rest => rest.run env s.step
  | .read line count status rest => rest.run env (s.read env line count status)
  | .putLine bytes rest => rest.run env (s.putLine env bytes)
  | .assign id value rest => rest.run env (s.step.update id (.flag value))
  | .choice guard yes no rest =>
    let next := if guard.eval s.store then yes.run env s.step else no.run env s.step
    rest.run env next
  | .loop index lower upper body rest =>
    let visits := Integer.iterationValues false lower upper
    rest.run env (iterations index (fun start => body.run env start) s.step visits)

def Block.bound : Block → Nat
  | .done => 0
  | .skip rest | .read _ _ _ rest | .putLine _ rest | .assign _ _ rest => 1 + rest.bound
  | .choice _ yes no rest => 1 + max yes.bound no.bound + rest.bound
  | .loop _ lower upper body rest => 1 + (upper + 1 - lower) * (1 + body.bound) + rest.bound

def Program.run (p : Program) (env : Environment) : State := p.body.run env {store := p.initial}

def Program.observe (p : Program) (env : Environment) : Output.Runtime.ProcessResult :=
  process (p.run env).events

/-- The checked evaluator uses actual store reads, actual String bounds,
actual target types and actual range and length tests. Every successful
result includes the same state, control cost and chronological events. -/
def checkedIterations (index : Nat) (body : State → Option State) (s : State) : List Int → Option State
  | [] => some s
  | value :: rest => do
    if !(decide (Integer.InRange value)) then none else
    let entered := s.step.update index (.integer value.toNat)
    let result ← body entered
    checkedIterations index body (result.update index (s.store index)) rest

def State.checkedRead (s : State) (env : Environment) (line count status : Nat) : Option State :=
  let r := readLine env.input s.cursor.reader
  match s.store line, s.store count, s.store status with
  | .buffer bytes, .integer _, .integer _ =>
    if line ≠ count ∧ line ≠ status ∧ count ≠ status ∧
        bytes.length = width ∧ r.line.length = bytes.length ∧
        Integer.InRange r.count ∧ Integer.InRange r.status
    then some (s.read env line count status) else none
  | _, _, _ => none

def Block.checked (env : Environment) (s : State) : Block → Option State
  | .done => some s
  | .skip rest => rest.checked env s.step
  | .read line count status rest => do
    let next ← s.checkedRead env line count status
    rest.checked env next
  | .putLine bytes rest =>
    if bytes.length ≤ maxSourceLength then rest.checked env (s.putLine env bytes) else none
  | .assign id value rest =>
    match s.store id with
    | .flag _ => rest.checked env (s.step.update id (.flag value))
    | _ => none
  | .choice guard yes no rest => do
    let truth ← guard.checked s.store
    let next ← if truth then yes.checked env s.step else no.checked env s.step
    rest.checked env next
  | .loop index lower upper body rest => do
    if !(decide (Integer.InRange lower ∧ Integer.InRange upper)) then none else
    let visits := Integer.iterationValues false lower upper
    let next ← checkedIterations index (fun start => body.checked env start) s.step visits
    rest.checked env next

def Program.checked (p : Program) (env : Environment) : Option State :=
  p.body.checked env {store := p.initial}

end Silver.LocalInput
