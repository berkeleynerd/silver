module

public import Silver.LocalInputSourceGuard

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 330000
set_option maxRecDepth 5000

structure State where
  position : Nat := 0
  frames : Frames := []
  nonempty : Bool := false
  reads : Bool := false
  outputs : Bool := false
  finished : Bool := false

/-- A source event refines the three native fields. In particular Basic
retains null versus assignment, and a resolved use holds the key of its
declaration, never the offset of the use. -/
inductive Action
  | invalid
  | object (n : Span) (initial : Value)
  | start
  | branch (g : Condition)
  | loop (n : Span) (lower upper : Nat)
  | more (g : Condition)
  | otherwise
  | close
  | read (line count status : Nat)
  | output (bytes : Source)
  | skip
  | assign (id : Nat) (value : Bool)
  | finish

abbrev Event := Parsed Action
def failure : Event := ⟨0, .invalid⟩

def State.phase (s : State) : Phase := top s.frames

def Fits (text : Source) (s : State) (e : Event) : Prop :=
  match e.item with
  | .invalid => False
  | .object n v => s.phase = .declarations ∧ n.Genuine text ∧
      scope s.frames n.first = none ∧ v.Valid
  | .start => s.phase = .declarations
  | .branch g => s.phase ≠ .declarations ∧ g.Valid (scope s.frames)
  | .loop n l u => s.phase ≠ .declarations ∧ n.Genuine text ∧
      scope s.frames n.first = none ∧ l ≤ maxSourceLength ∧ u ≤ maxSourceLength
  | .more g => s.phase = .thenArm ∧ s.nonempty = true ∧ g.Valid (scope s.frames)
  | .otherwise => s.phase = .thenArm ∧ s.nonempty = true
  | .close => (s.phase = .thenArm ∨ s.phase = .elseArm ∨ s.phase = .loopBody) ∧
      s.nonempty = true
  | .read b n c => s.phase ≠ .declarations ∧ Targets (scope s.frames) b n c
  | .output bytes => s.phase ≠ .declarations ∧ (Sequence.Effect.output bytes).Valid
  | .skip => s.phase ≠ .declarations
  | .assign id _ => s.phase ≠ .declarations ∧ scope s.frames id = some .flag
  | .finish => s.phase = .main ∧ s.nonempty = true ∧ s.reads = true ∧ e.after = text.length + 1

def declaration (text : Source) (fs : Frames) (n : Span) : Event :=
  let mark := identifier text (take text n.after .colon)
  let start := take text mark.after .assign
  if fresh text fs n then
    if isWord text mark .string then
      let item := literal text start
      if item.value ≠ width then failure else
        ⟨take text item.after .semi, .object n (.buffer (contents text start))⟩
    else if isWord text mark .integer then
      let item := number text start
      ⟨take text item.after .semi, .object n (.integer item.value)⟩
    else if isWord text mark .boolean then
      let item := flag text start
      ⟨take text item.1 .semi, .object n (.flag item.2)⟩
    else failure
  else failure

theorem declaration_fits {text : Source} {s : State} (wf : Scoped text s.frames)
    (phase : s.phase = .declarations) (pos : Nat)
    (ok : (declaration text s.frames (identifier text pos)).after ≠ 0) :
    Fits text s (declaration text s.frames (identifier text pos)) := by
  simp only [declaration] at ok ⊢
  split at ok
  · rename_i free
    have key := wf.newKey free
    rw [ite_eq_left free]
    split at ok
    · rename_i str
      rw [ite_eq_left str]
      split at ok
      · exact (ok rfl).elim
      · rename_i size
        rw [ite_eq_right size]
        dsimp only at ok
        have item := literal_source (take_input ok)
        exact ⟨phase, key.1, key.2, item.2.2.2.2.trans (Decidable.not_not.mp size),
          (Output.literalAt_bounds item.2.2.2.1).2.2⟩
    · rename_i other
      rw [ite_eq_right other]
      split at ok
      · rename_i int
        rw [ite_eq_left int]
        dsimp only at ok
        exact ⟨phase, key.1, key.2, (number_bounds (take_input ok)).2.2.2⟩
      · rename_i otherMark
        rw [ite_eq_right otherMark]
        split at ok
        · rename_i bool
          rw [ite_eq_left bool]
          exact ⟨phase, key.1, key.2, trivial⟩
        · exact (ok rfl).elim
  · exact (ok rfl).elim

def countedLoop (text : Source) (fs : Frames) (pos : Nat) : Event :=
  let name := identifier text pos
  let low := number text (take text name.after .inK)
  let high := number text (take text low.after .range)
  if fresh text fs name then
    ⟨take text high.after .loopK, .loop name low.value high.value⟩
  else failure

theorem countedLoop_fits {text : Source} {s : State} (wf : Scoped text s.frames)
    (phase : s.phase ≠ .declarations) (pos : Nat)
    (ok : (countedLoop text s.frames pos).after ≠ 0) :
    Fits text s (countedLoop text s.frames pos) := by
  simp only [countedLoop] at ok ⊢
  split at ok
  · rename_i free
    have key := wf.newKey free
    rw [ite_eq_left free]
    dsimp only at ok
    have high := number_bounds (take_input ok)
    have low := number_bounds (take_input high.1)
    exact ⟨phase, key.1, key.2, low.2.2.2, high.2.2.2⟩
  · exact (ok rfl).elim

def readCall (text : Source) (fs : Frames) (p : Nat) : Event :=
  let childAfter := take text (take text p .input) .dot
  let read := take text childAfter .readLine
  let line := identifier text (take text read .left)
  let count := identifier text (take text line.after .comma)
  let status := identifier text (take text count.after .comma)
  let a := lookup text line fs
  let b := lookup text count fs
  let c := lookup text status fs
  if a.kind ≠ some .buffer ∨ b.kind ≠ some .integer ∨ c.kind ≠ some .integer ∨
      b.name.first = c.name.first then failure
  else ⟨take text (take text status.after .right) .semi,
    .read a.name.first b.name.first c.name.first⟩

def ioCall (text : Source) (fs : Frames) (pos : Nat) : Event :=
  let pre := take text pos .dot
  let put := take text pre .putLine
  if put ≠ 0 then
    let arg := take text put .left
    let item := literal text arg
    ⟨take text (take text item.after .right) .semi, .output (contents text arg)⟩
  else readCall text fs pre

theorem readCall_fits {text : Source} {s : State} (wf : Scoped text s.frames)
    (phase : s.phase ≠ .declarations) (pos : Nat)
    (ok : (readCall text s.frames pos).after ≠ 0) :
    Fits text s (readCall text s.frames pos) := by
  simp only [readCall] at ok ⊢
  split at ok
  · exact (ok rfl).elim
  · rename_i legal
    rw [ite_eq_right legal]
    simp only [not_or, Decidable.not_not] at legal
    exact ⟨phase, wf.resolve _ legal.1, wf.resolve _ legal.2.1,
      wf.resolve _ legal.2.2.1, legal.2.2.2⟩

theorem ioCall_fits {text : Source} {s : State} (valid : Names.ValidText text)
    (wf : Scoped text s.frames) (phase : s.phase ≠ .declarations) (pos : Nat)
    (ok : (ioCall text s.frames pos).after ≠ 0) :
    Fits text s (ioCall text s.frames pos) := by
  simp only [ioCall] at ok ⊢
  split at ok
  · rename_i put
    rw [ite_eq_left put]
    dsimp only at ok
    exact ⟨phase, literal_valid valid (take_input (take_input ok))⟩
  · rename_i read
    rw [ite_eq_right read]
    exact readCall_fits wf phase _ ok

def close (text : Source) (s : State) (pos : Nat) : Event :=
  if s.nonempty then
    match s.phase with
    | .main =>
      let last := next text (take text (take text pos .main) .semi)
      if last = text.length + 1 ∧ s.reads then ⟨last, .finish⟩ else failure
    | .thenArm | .elseArm => ⟨take text (take text pos .ifK) .semi, .close⟩
    | .loopBody => ⟨take text (take text pos .loopK) .semi, .close⟩
    | .declarations => failure
  else failure

theorem close_fits (text : Source) (s : State) (pos : Nat)
    (ok : (close text s pos).after ≠ 0) : Fits text s (close text s pos) := by
  unfold close at ok ⊢
  split at ok
  · rename_i full
    rw [ite_eq_left full]
    cases phase : s.phase <;> simp only [phase] at ok
    · exact (ok rfl).elim
    · split at ok
      · rename_i done
        rw [ite_eq_left done]
        exact ⟨phase, full, done.2, done.1⟩
      · exact (ok rfl).elim
    · exact ⟨.inl phase, full⟩
    · exact ⟨.inr (.inl phase), full⟩
    · exact ⟨.inr (.inr phase), full⟩
  · exact (ok rfl).elim

def armReady (s : State) : Bool := s.nonempty && decide (s.phase = .thenArm)

def armGuard (text : Source) (fs : Frames) (pos : Nat) (f : Condition → Action) : Event :=
  let g := guard text fs pos
  ⟨g.after, f g.item⟩

def statement (text : Source) (s : State) (n : Span) : Event :=
  if isWord text n .endK then close text s n.after
  else if isWord text n .forK then countedLoop text s.frames n.after
  else if isWord text n .ifK then armGuard text s.frames n.after .branch
  else if isWord text n .elsifK then
    if armReady s then armGuard text s.frames n.after .more else failure
  else if isWord text n .elseK then
    if armReady s then ⟨n.after, .otherwise⟩ else failure
  else if isWord text n .nullK then ⟨take text n.after .semi, .skip⟩
  else if isWord text n .silverIO then ioCall text s.frames n.after
  else if (lookup text n s.frames).kind = some .flag then
    let value := flag text (take text n.after .assign)
    ⟨take text value.1 .semi, .assign (lookup text n s.frames).name.first value.2⟩
  else failure

theorem ready {s : State} (h : armReady s = true) :
    s.phase = .thenArm ∧ s.nonempty = true := by
  simp only [armReady, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, h.1⟩

theorem statement_fits {text : Source} {s : State} (valid : Names.ValidText text)
    (wf : Scoped text s.frames) (phase : s.phase ≠ .declarations) (n : Span)
    (ok : (statement text s n).after ≠ 0) :
    Fits text s (statement text s n) := by
  unfold statement at ok ⊢
  split
  · rename_i test
    rw [ite_eq_left test] at ok
    exact close_fits _ _ _ ok
  · rename_i test
    rw [ite_eq_right test] at ok
    split
    · rename_i loopTest
      rw [ite_eq_left loopTest] at ok
      exact countedLoop_fits wf phase _ ok
    · rename_i loopTest
      rw [ite_eq_right loopTest] at ok
      split
      · rename_i cond
        rw [ite_eq_left cond] at ok
        exact ⟨phase, guard_valid (pos := n.after) wf ok⟩
      · rename_i cond
        rw [ite_eq_right cond] at ok
        split
        · rename_i more
          rw [ite_eq_left more] at ok
          split at ok
          · rename_i arm
            rw [ite_eq_left arm]
            exact ⟨(ready arm).1, (ready arm).2, guard_valid (pos := n.after) wf ok⟩
          · exact (ok rfl).elim
        · rename_i more
          rw [ite_eq_right more] at ok
          split
          · rename_i last
            rw [ite_eq_left last] at ok
            split at ok
            · rename_i arm
              rw [ite_eq_left arm]
              exact ready arm
            · exact (ok rfl).elim
          · rename_i last
            rw [ite_eq_right last] at ok
            split
            · exact phase
            · rename_i skip
              rw [ite_eq_right skip] at ok
              split at ok
              · rename_i io
                rw [ite_eq_left io]
                exact ioCall_fits valid wf phase _ ok
              · rename_i io
                rw [ite_eq_right io]
                split at ok
                · rename_i flag
                  rw [ite_eq_left flag]
                  exact ⟨phase, wf.resolve n flag⟩
                · exact (ok rfl).elim

def readEvent (text : Source) (s : State) : Event :=
  let n := identifier text s.position
  if n = {} then failure
  else if s.phase = .declarations then
    if isWord text n .beginK then ⟨n.after, .start⟩ else declaration text s.frames n
  else statement text s n

theorem readEvent_fits {text : Source} {s : State} (valid : Names.ValidText text)
    (wf : Scoped text s.frames) (ok : (readEvent text s).after ≠ 0) :
    Fits text s (readEvent text s) := by
  simp only [readEvent] at ok ⊢
  split at ok
  · exact (ok rfl).elim
  · rename_i name
    rw [ite_eq_right name]
    split at ok
    · rename_i objects
      rw [ite_eq_left objects]
      split at ok
      · rename_i start
        rw [ite_eq_left start]
        exact objects
      · rename_i decl
        rw [ite_eq_right decl]
        exact declaration_fits wf objects s.position ok
    · rename_i stmts
      rw [ite_eq_right stmts]
      exact statement_fits valid wf stmts _ ok

end Silver.LocalInput.Scanner
