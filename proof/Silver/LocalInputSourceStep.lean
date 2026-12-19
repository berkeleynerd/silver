module

public import Silver.LocalInputSourceEvent

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 700000

/-- Erase payloads before the machine transition. Both null and Boolean
assignment are Basic. Only defining names survive a push. -/
inductive Op
  | bad
  | push (frame : Frame)
  | nextArm
  | lastArm
  | closeBlock
  | readCall
  | outputCall
  | basic
  | finish

def Action.op (p : Nat) : Action → Op
  | .invalid => .bad
  | .object n v => .push (.binding v.kind n p)
  | .start => .push (.marker .main p)
  | .branch _ => .push (.marker .thenArm p)
  | .loop n _ _ => .push (.binding .index n p)
  | .more _ => .nextArm
  | .otherwise => .lastArm
  | .close => .closeBlock
  | .read .. => .readCall
  | .output _ => .outputCall
  | .skip | .assign .. => .basic
  | .finish => .finish

def Op.reads : Op → Bool | .readCall => true | _ => false
def Op.outputs : Op → Bool | .outputCall => true | _ => false

def enabled (s : State) : Op → Bool
  | .bad => false
  | .push _ => s.frames.length != maxSourceLength
  | .lastArm | .closeBlock => s.frames.length != 0
  | _ => true

def update (s : State) (p : Nat) (op : Op) : State :=
  match op with
  | .bad => {s with position := p}
  | .push frame => {s with position := p, frames := frame :: s.frames, nonempty := false}
  | .nextArm => {s with position := p, nonempty := false}
  | .lastArm =>
    {s with position := p, frames := .marker .elseArm p :: s.frames.tail, nonempty := false}
  | .closeBlock => {s with position := p, frames := s.frames.tail, nonempty := true}
  | .readCall | .outputCall | .basic =>
    {s with position := p, nonempty := true, reads := s.reads || op.reads, outputs := s.outputs || op.outputs}
  | .finish => {s with position := p, finished := true}

@[simp] theorem update_position (s : State) (p : Nat) (op : Op) :
    (update s p op).position = p := by cases op <;> rfl

def transition (text : Source) (s : State) (p : Nat) (op : Op) : State :=
  if s.position + 1 ≤ p ∧ p ≤ text.length + 1 then
    if enabled s op then update s p op else {s with position := 0}
  else {s with position := 0}

def move (text : Source) (s : State) (e : Event) : State :=
  transition text s e.after (e.item.op e.after)

def step (text : Source) (s : State) : State :=
  move text s (readEvent text s)

theorem move_ok {text : Source} {s : State} {e : Event}
    (ok : (move text s e).position ≠ 0) :
    s.position < e.after ∧ e.after ≤ text.length + 1 ∧ enabled s (e.item.op e.after) = true ∧
      move text s e = update s e.after (e.item.op e.after) := by
  unfold move transition at *
  split at ok
  · rename_i bound
    rw [ite_eq_left bound]
    split at ok
    · rename_i good
      exact ⟨bound.1, bound.2, good, ite_eq_left good⟩
    · exact (ok rfl).elim
  · exact (ok rfl).elim

theorem step_progress {text : Source} {s : State} (ok : (step text s).position ≠ 0) :
    s.position < (step text s).position ∧ (step text s).position ≤ text.length + 1 := by
  unfold step at *
  have h := move_ok ok
  rw [h.2.2.2, update_position]
  exact ⟨h.1, h.2.1⟩

theorem step_depth {text : Source} {s : State} (ok : (step text s).position ≠ 0)
    (depth : s.frames.length < s.position) :
    (step text s).frames.length < (step text s).position := by
  have progress := (step_progress ok).1
  unfold step at *
  have h := move_ok ok
  rw [h.2.2.2, update_position] at progress ⊢
  generalize op : (readEvent text s).item.op (readEvent text s).after = op'
  cases op' <;> simp only [update, List.length_cons, List.length_tail] <;> omega

def admissible (text : Source) : Bool :=
  decide (0 < text.length ∧ text.length ≤ maxSourceLength) && text.all allowedCharacter

def startingAt (p : Nat) : State := {position := p}

theorem startingAt_position (p : Nat) : (startingAt p).position = p := rfl

def initial (text : Source) : State := startingAt (header text)

/-- The Ghost Suffix recurrence gives the same observable result as
iteration. Rejection clears the output flag even after an earlier put. -/
def suffix (text : Source) (s : State) : Bool × Bool :=
  if s.position = 0 then (false, false)
  else if s.finished then (true, s.outputs)
  else if (step text s).position = 0 then (false, false)
  else suffix text (step text s)
termination_by text.length + 1 - s.position
decreasing_by
  rename_i ok
  have h := step_progress ok
  omega

theorem loop_equation (text : Source) (s : State) :
    suffix text s = if s.position ≠ 0 ∧ !s.finished then suffix text (step text s)
      else if s.position = 0 then (false, false) else (true, s.outputs) := by
  rw [suffix]
  by_cases stopped : s.position = 0
  · simp [stopped]
  · cases done : s.finished
    · by_cases failed : (step text s).position = 0
      · have abort : suffix text (step text s) = (false, false) := by
          rw [suffix]; simp [failed]
        simp [failed, stopped, abort]
      · simp [failed, stopped]
    · simp [stopped]

def analyze (text : Source) : Bool × Bool :=
  if admissible text then suffix text (initial text) else (false, false)

end Silver.LocalInput.Scanner
