module

public import Silver.LocalInputSourceBuilder

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 500000

/-- In the declaration phase no statement, read or output has been
processed. From begin onwards every completion preserves a typed body. -/
inductive Progress (fs : Frames) : Bool → Bool → Builder → Prop
  | objects {ds} (declared : Declared fs ds) (phase : top fs = .declarations) :
      Progress fs false false {ds}
  | body {r o b} (building : Building fs r o b) : Progress fs r o b

theorem Progress.objectsOnly {fs : Frames} {r o : Bool} {b : Builder}
    (progress : Progress fs r o b) (phase : top fs = .declarations) :
    r = false ∧ o = false ∧ b = {ds := b.ds} ∧ Declared fs b.ds := by
  cases progress with
  | objects declared _ => exact ⟨rfl, rfl, rfl, declared⟩
  | body h => exact (h.phase phase).elim

theorem Progress.building {fs : Frames} {r o : Bool} {b : Builder}
    (progress : Progress fs r o b) (phase : top fs ≠ .declarations) :
    Building fs r o b := by
  cases progress with
  | objects _ wrong => contradiction
  | body h => exact h

theorem Scoped.tail {text : Source} {fs : Frames} (wf : Scoped text fs) :
    Scoped text fs.tail := by
  cases wf with
  | empty => exact .empty
  | marker h | binding h _ _ => exact h

def Done (text : Source) (s : State) (b : Builder) : Prop :=
  s.position = text.length + 1 ∧ b.result.Valid ∧ s.outputs = b.result.body.outputs

structure Invariant (text : Source) (s : State) (b : Builder) : Prop where
  names : Scoped text s.frames
  progress : Progress s.frames s.reads s.outputs b
  done : s.finished = true → Done text s b

theorem starting (text : Source) : Invariant text (initial text) {} :=
  ⟨.empty, .objects ⟨trivial, rfl⟩ rfl, by intro impossible; contradiction⟩

theorem Progress.object {fs : Frames} {r o : Bool} {b : Builder}
    (h : Progress fs r o b) (phase : top fs = .declarations)
    (n : Span) (v : Value) (p : Nat) (unused : scope fs n.first = none) (valid : v.Valid) :
    Progress (.binding v.kind n p :: fs) r o (b.advance (.object n v)) := by
  obtain ⟨rfl, rfl, form, declared⟩ := h.objectsOnly phase
  rw [form]
  exact .objects (declared.push n v p unused valid) (by cases v <;> rfl)

theorem Progress.start {fs : Frames} {r o : Bool} {b : Builder}
    (h : Progress fs r o b) (phase : top fs = .declarations) (p : Nat) :
    Progress (.marker .main p :: fs) r o b := by
  obtain ⟨rfl, rfl, form, declared⟩ := h.objectsOnly phase
  rw [form]
  apply Progress.body
  intro k rest
  exact .main declared rest (Bool.false_or _).symm (Bool.false_or _).symm

theorem armPhase {s : State} (arm : s.phase = .thenArm) : top s.frames ≠ .declarations := by
  change s.phase ≠ .declarations
  simp [arm]

theorem update_invariant {text : Source} {s : State} {b : Builder}
    (inv : Invariant text s b) (live : s.finished = false) (p : Nat) (a : Action)
    (fits : Fits text s ⟨p, a⟩) :
    Invariant text (update s p (a.op p)) (b.advance a) := by
  have wf := inv.names
  have progress := inv.progress
  cases a with
  | invalid => exact False.elim fits
  | object n v =>
    rcases fits with ⟨phase, genuine, unused, valid⟩
    exact ⟨.binding wf genuine unused, progress.object phase n v p unused valid,
      fun impossible => nomatch live.symm.trans impossible⟩
  | start =>
    exact ⟨.marker wf, progress.start fits p, fun impossible => nomatch live.symm.trans impossible⟩
  | branch g =>
    rcases fits with ⟨phase, guard⟩
    exact ⟨.marker wf, .body ((progress.building phase).choice p g guard),
      fun impossible => nomatch live.symm.trans impossible⟩
  | loop n l u =>
    rcases fits with ⟨phase, genuine, unused, low, high⟩
    exact ⟨.binding wf genuine unused,
      .body ((progress.building phase).loop p n l u unused low high),
      fun impossible => nomatch live.symm.trans impossible⟩
  | more g =>
    rcases fits with ⟨arm, _, guard⟩
    exact ⟨wf, .body ((progress.building (armPhase arm)).more arm g guard),
      fun impossible => nomatch live.symm.trans impossible⟩
  | otherwise =>
    rcases fits with ⟨arm, _⟩
    exact ⟨.marker wf.tail, .body ((progress.building (armPhase arm)).otherwise arm p),
      fun impossible => nomatch live.symm.trans impossible⟩
  | close =>
    rcases fits with ⟨nested, _⟩
    have body : s.phase ≠ .declarations := by
      rcases nested with arm | arm | arm <;> simp [arm]
    exact ⟨wf.tail, .body ((progress.building body).close nested),
      fun impossible => nomatch live.symm.trans impossible⟩
  | read a i j =>
    rcases fits with ⟨phase, targets⟩
    refine ⟨wf, .body ?_, fun impossible => nomatch live.symm.trans impossible⟩
    have joined := (progress.building phase).read a i j targets
    simp only [Action.op, update, Op.reads, Op.outputs, Bool.or_true, Bool.or_false] at joined ⊢
    exact joined
  | output bytes =>
    rcases fits with ⟨phase, valid⟩
    refine ⟨wf, .body ?_, fun impossible => nomatch live.symm.trans impossible⟩
    have joined := (progress.building phase).output bytes valid
    simp only [Action.op, update, Op.reads, Op.outputs, Bool.or_true, Bool.or_false] at joined ⊢
    exact joined
  | skip =>
    refine ⟨wf, .body ?_, fun impossible => nomatch live.symm.trans impossible⟩
    have joined := (progress.building fits).skip
    simp only [Action.op, update, Op.reads, Op.outputs, Bool.or_false] at joined ⊢
    exact joined
  | assign i v =>
    rcases fits with ⟨phase, flag⟩
    refine ⟨wf, .body ?_, fun impossible => nomatch live.symm.trans impossible⟩
    have joined := (progress.building phase).assign i v flag
    simp only [Action.op, update, Op.reads, Op.outputs, Bool.or_false] at joined ⊢
    exact joined
  | finish =>
    rcases fits with ⟨main, _, reads, eof⟩
    have body := progress.building (show s.phase ≠ .declarations by simp [main])
    rw [reads] at body
    exact ⟨wf, progress, fun _ => ⟨eof, (body.finish main).1, (body.finish main).2.symm⟩⟩

theorem step_invariant {text : Source} {s : State} {b : Builder}
    (valid : Names.ValidText text) (inv : Invariant text s b) (live : s.finished = false)
    (ok : (step text s).position ≠ 0) :
    Invariant text (step text s) (b.advance (readEvent text s).item) := by
  unfold step at *
  have result := move_ok ok
  have after : (readEvent text s).after ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt result.1)
  have fits := readEvent_fits valid inv.names after
  rw [result.2.2.2]
  exact update_invariant inv live _ _ fits

end Silver.LocalInput.Scanner
