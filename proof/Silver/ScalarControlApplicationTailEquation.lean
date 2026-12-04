module

public import Silver.ScalarControlApplicationRank

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageBodies
open Ordinary (OriginalBody Scope)

theorem below_progress {file parent scope before routine} {run : Invocation → ApplicationScan}
    (later : parent.before.scan.position < before.scan.position) (bound : before.scan.position ≤ file.prefixBytes.length + 1) :
    below file parent run ⟨routine, scope, before⟩ = run ⟨routine, scope, before⟩ :=
  ite_eq_left (Invocation.progress later bound)

theorem tail_statement_rank {file scope before stop required current}
    (reached : before.scan.position ≤ current.scan.position) (bound : current.scan.position ≤ file.prefixBytes.length + 1) :
    (Invocation.mk .statement scope current).weight file < (Invocation.mk (.tail stop required) scope before).weight file := by
  rcases Nat.eq_or_lt_of_le reached with equal | later
  · exact Invocation.stage equal.symm (by simp [Routine.rank])
  · exact Invocation.progress later bound

private theorem transition_at {frame : ApplicationTail.Frame} {a b : ApplicationTail.Reader} {state : TailState}
    (same : frame.statement a state.value = frame.statement b state.value) (stop : BodyStop) (required : Bool) :
    frame.transition a stop required state = frame.transition b stop required state := by
  exact congrArg (fun result : ApplicationScan =>
    if state.value.scan.position ≠ 0 ∧ !atBodyStop frame.text state.value.scan.position stop then
      if result.scan.position ≤ state.value.scan.position then TailStep.returned (invalidApplication result)
      else TailStep.continued ⟨result, true⟩
    else if state.value.scan.position = 0 ∨ (required = true ∧ state.seen = false) then .returned (invalidApplication state.value)
    else .returned state.value) same

theorem tail_run_at {frame : ApplicationTail.Frame} {a b : ApplicationTail.Reader} {input stop required}
    {legal : ApplicationScan → Prop} (initial : legal input)
    (same : ∀ current, legal current → frame.statement a current = frame.statement b current)
    (next : ∀ current, legal current → current.scan.position < (frame.statement b current).scan.position →
      legal (frame.statement b current)) : frame.run a input stop required = frame.run b input stop required := by
  have walk (n : Nat) (state : TailState) (valid : legal state.value) :
      tailFuel (frame.transition a stop required) n state = tailFuel (frame.transition b stop required) n state := by
    induction n generalizing state with
    | zero => rfl
    | succ n ih =>
      simp only [tailFuel, transition_at (same state.value valid)]
      cases step : frame.transition b stop required state with
      | returned => rfl
      | continued child =>
        obtain ⟨_, _, adv, value, _⟩ := ApplicationTail.Frame.continued step
        apply ih child
        rw [value] at adv ⊢
        exact next _ valid adv
  exact congrArg (fun value : Option ApplicationScan => value.getD (invalidApplication input))
    (walk (frame.fuel input) ⟨input, false⟩ initial)

/-- The ranked tail invokes the full original statement reader at every
actually reached cursor, including a rejected, stalled or final iteration. -/
theorem body_equation {file} (p : OriginalBody file) {scope before stop required}
    (family : Family p scope) (entry : p.Entry scope before) (states : PriorStates scope before) :
    body p scope before stop required = tail (stepOf (scan p)) scope before stop required := by
  let site : Invocation := ⟨.tail stop required, scope, before⟩
  let frame := tailFrame scope
  let small := stepOf (below file site (scan p))
  let full := stepOf (scan p)
  let legal := fun current : ApplicationScan =>
    p.Entry scope current ∧ PriorStates scope current ∧ before.scan.position ≤ current.scan.position
  have reads (current : ApplicationScan) (ok : legal current) :
      frame.statement (reader small) current = frame.statement (reader full) current :=
    ite_eq_left (tail_statement_rank (scope := scope) ok.2.2 ok.1.bounded)
  have advances (current : ApplicationScan) (ok : legal current)
      (advance : current.scan.position < (frame.statement (reader full) current).scan.position) :
      legal (frame.statement (reader full) current) := by
    have found := scan_result p ⟨.statement, scope, current⟩ p.layout family ok.1 ok.2.1
      (Nat.ne_of_gt (Nat.zero_lt_of_lt advance))
    exact ⟨found.1.entry, ok.2.1.forward found.1.forward, Nat.le_trans ok.2.2 found.1.forward⟩
  have equal := tail_run_at (input := before) (stop := stop) (required := required) (legal := legal)
    ⟨entry, states, Nat.le_refl _⟩ reads advances
  change scan p site = _
  rw [scan_eq]
  change tail small scope before stop required = tail full scope before stop required
  unfold tail
  rw [show (tailFrame scope).run (reader small) before stop required = _ from equal]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
