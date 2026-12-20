module

public import Silver.LocalInputSourceInvariant

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 450000

/-- The deterministic tree reading follows the same cursor and frame
transitions as the executable loop. No post-parse validity filter or
proof result participates in the acceptance decision. -/
def harvest (text : Source) (s : State) (b : Builder) : Option Program :=
  if s.position = 0 then none
  else if s.finished then some b.result
  else if (step text s).position = 0 then none
  else harvest text (step text s) (b.advance (readEvent text s).item)
termination_by text.length + 1 - s.position
decreasing_by
  rename_i ok
  have h := step_progress ok
  omega

def decode (text : Source) : Option Program :=
  if admissible text then harvest text (initial text) {} else none

/-- Relational source reading. Every event has a nonempty source interval,
one checked scope before it and a fitting syntactic payload. End Main
consumes the trailing trivia up to exactly the one-past cursor. -/
inductive Path (text : Source) : State → Builder → Program → Prop
  | done {s : State} {b : Builder} :
    s.position ≠ 0 → s.finished = true → s.position = text.length + 1 →
    Path text s b b.result
  | event {s : State} {b : Builder} {p : Program} :
    s.position ≠ 0 → s.finished = false → Scoped text s.frames →
    Fits text s (readEvent text s) →
    s.frames.length < s.position → s.frames.length ≤ maxSourceLength →
    s.position < (step text s).position → (step text s).position ≤ text.length + 1 →
    Path text (step text s) (b.advance (readEvent text s).item) p →
    Path text s b p

def Reading (text : Source) (p : Program) : Prop :=
  Names.ValidText text ∧ text.all allowedCharacter = true ∧
    Path text (initial text) {} p

theorem Path.actual {text : Source} {s : State} {b : Builder} {p : Program}
    (path : Path text s b p) : harvest text s b = some p := by
  induction path with
  | done live finished _ => rw [harvest, ite_eq_right live, ite_eq_left finished]
  | event live pending _ _ _ _ next _ _ ih =>
    have ok := Nat.ne_of_gt (Nat.zero_lt_of_lt next)
    rw [harvest, ite_eq_right live, ite_eq_right (Bool.eq_false_iff.mp pending), ite_eq_right ok]
    exact ih

theorem Path.typed {text : Source} {s : State} {b : Builder} {p : Program}
    (path : Path text s b p) (valid : Names.ValidText text) (inv : Invariant text s b) :
    p.Valid ∧ suffix text s = (true, p.body.outputs) := by
  induction path with
  | done live finished _ =>
    have concluded := inv.done finished
    rw [suffix, ite_eq_right live, ite_eq_left finished, concluded.2.2]
    exact ⟨concluded.2.1, rfl⟩
  | event live pending _ _ _ _ next _ _ ih =>
    have ok := Nat.ne_of_gt (Nat.zero_lt_of_lt next)
    rw [suffix, ite_eq_right live, ite_eq_right (Bool.eq_false_iff.mp pending), ite_eq_right ok]
    exact ih (step_invariant valid inv pending ok)

theorem path_of_harvest {text : Source} {s : State} {b : Builder} {p : Program}
    (valid : Names.ValidText text) (inv : Invariant text s b)
    (depth : s.frames.length < s.position)
    (success : harvest text s b = some p) : Path text s b p := by
  rw [harvest] at success
  split at success
  · contradiction
  · rename_i live
    split at success
    · rename_i finished
      cases success
      exact .done live finished (inv.done finished).1
    · rename_i pending
      split at success
      · contradiction
      · rename_i ok
        have more := Bool.eq_false_iff.mpr pending
        have range := step_progress ok
        have bound := valid.2
        have event := move_ok (e := readEvent text s) ok
        have fits := readEvent_fits valid inv.names (Nat.ne_of_gt (Nat.zero_lt_of_lt event.1))
        exact .event live more inv.names fits depth (by omega) range.1 range.2
          (path_of_harvest valid (step_invariant valid inv more ok) (step_depth ok depth) success)
termination_by text.length + 1 - s.position
decreasing_by omega

theorem accepted_harvest (text : Source) (s : State) (b : Builder) :
    (suffix text s).1 = (harvest text s b).isSome := by
  rw [suffix, harvest]
  by_cases dead : s.position = 0
  · simp [dead]
  · by_cases done : s.finished = true
    · simp [dead, done]
    · by_cases stop : (step text s).position = 0
      · simp [dead, done, stop]
      · simp only [dead, done, stop, ↓reduceIte]
        exact accepted_harvest text (step text s) _
termination_by text.length + 1 - s.position
decreasing_by
  have h := step_progress stop
  omega

theorem rejected_suffix (text : Source) (s : State)
    (rejected : (suffix text s).1 = false) : suffix text s = (false, false) := by
  rw [suffix] at rejected ⊢
  split
  · rfl
  · rename_i live
    rw [ite_eq_right live] at rejected
    split
    · rename_i finished
      rw [ite_eq_left finished] at rejected
      contradiction
    · rename_i pending
      rw [ite_eq_right pending] at rejected
      split
      · rfl
      · rename_i ok
        rw [ite_eq_right ok] at rejected
        exact rejected_suffix _ _ rejected
termination_by text.length + 1 - s.position
decreasing_by
  rename_i ok
  have h := step_progress ok
  omega

theorem admissible_iff (text : Source) :
    admissible text = true ↔ Names.ValidText text ∧ text.all allowedCharacter = true := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, Names.ValidText]

theorem harvest_start {text : Source} {s : State} {b : Builder} {p : Program}
    (ok : harvest text s b = some p) : s.position ≠ 0 := by
  intro zero
  rw [harvest, ite_eq_left zero] at ok
  contradiction

theorem reading_iff {text : Source} {p : Program} :
    Reading text p ↔ decode text = some p := by
  constructor
  · rintro ⟨valid, bytes, path⟩
    rw [decode, ite_eq_left ((admissible_iff _).mpr ⟨valid, bytes⟩)]
    exact path.actual
  · intro parsed
    unfold decode at parsed
    split at parsed
    · rename_i good
      obtain ⟨valid, bytes⟩ := (admissible_iff _).mp good
      have depth : (initial text).frames.length < (initial text).position :=
        Nat.pos_of_ne_zero (n := (initial text).position) (harvest_start parsed)
      exact ⟨valid, bytes, path_of_harvest valid (starting text) depth parsed⟩
    · contradiction

theorem accepted_iff {text : Source} :
    (analyze text).1 = true ↔ ∃ p, decode text = some p := by
  unfold analyze decode
  split
  · rw [accepted_harvest text (initial text) {}]
    exact Option.isSome_iff_exists
  · simp

theorem Reading.prefix {text : Source} {p : Program} (reading : Reading text p) :
    Prefix text := by
  obtain ⟨valid, allowed, path⟩ := reading
  apply header_prefix valid allowed
  have live := harvest_start (s := initial text) (b := {}) (p := p) path.actual
  rw [initial, startingAt_position] at live
  exact live

theorem Reading.summary {text : Source} {p : Program} (reading : Reading text p) :
    p.Valid ∧ analyze text = (true, p.body.outputs) := by
  obtain ⟨valid, allowed, path⟩ := reading
  rw [analyze, ite_eq_left ((admissible_iff text).mpr ⟨valid, allowed⟩)]
  exact path.typed valid (starting text)

theorem decoded {text : Source} {p : Program} (parsed : decode text = some p) :
    Prefix text ∧ p.Valid ∧ (analyze text).2 = p.body.outputs := by
  have reading := reading_iff.mpr parsed
  exact ⟨reading.prefix, reading.summary.1, congrArg Prod.snd reading.summary.2⟩

theorem unique {text : Source} {p q : Program} (left : Reading text p)
    (right : Reading text q) : p = q :=
  Option.some.inj ((reading_iff.mp left).symm.trans (reading_iff.mp right))

theorem output_iff {text : Source} :
    (analyze text).2 = true ↔ ∃ p, Reading text p ∧ p.body.outputs = true := by
  constructor
  · intro out
    cases ok : (analyze text).1
    · unfold analyze at ok out
      split at ok
      · rename_i good
        rw [ite_eq_left good, rejected_suffix _ _ ok] at out
        contradiction
      · rename_i bad
        rw [ite_eq_right bad] at out
        contradiction
    · obtain ⟨p, parsed⟩ := accepted_iff.mp ok
      exact ⟨p, reading_iff.mpr parsed, (decoded parsed).2.2.symm.trans out⟩
  · rintro ⟨p, reading, out⟩
    exact (decoded (reading_iff.mp reading)).2.2.trans out

end Silver.LocalInput.Scanner
