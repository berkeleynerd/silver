module

public import Silver.ScalarControlOrdinaryRank

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative Compose ApplicationPackages

noncomputable def OriginalBody.actual {file} (p : OriginalBody file) : BodyReader :=
  fun routine scope before => p.nativeRead ⟨routine, scope, before⟩

theorem below_stage {file} {run : Invocation → ApplicationScan} {caller child : Routine} {scope before}
    (rank : child.nativeRank < caller.nativeRank) :
    below file ⟨caller, scope, before⟩ run child scope before = run ⟨child, scope, before⟩ :=
  ite_eq_left (Invocation.stage (file := file)
    (parent := ⟨caller, scope, before⟩) (child := ⟨child, scope, before⟩) rfl rank)

theorem below_progress {file} {run : Invocation → ApplicationScan} {site : Invocation} {child scope before}
    (forward : site.before.scan.position < before.scan.position) (bounded : before.scan.position ≤ file.prefixBytes.length + 1) :
    below file site run child scope before = run ⟨child, scope, before⟩ :=
  ite_eq_left (Invocation.progress forward bounded)

theorem OriginalBody.actual_sound {file} (p : OriginalBody file) : p.SoundCalls p.actual :=
  fun routine scope before place entry selected accepted => p.native_result ⟨routine, scope, before⟩ place entry selected accepted

theorem OriginalBody.statement_equation {file} (p : OriginalBody file) (scope before) :
    p.actual .statement scope before = model (p.recursive p.actual) {scope, before} dispatch := by
  change p.nativeRead ⟨.statement, scope, before⟩ = _
  rw [p.nativeRead_eq]
  change model _ _ dispatch = model _ _ dispatch
  rw [dispatch_eq, dispatch_eq]
  dsimp only [OriginalBody.recursive, OriginalBody.actual]
  rw [below_stage (child := .conditional) (by decide), below_stage (child := .loopBody) (by decide)]

theorem OriginalBody.tail_equation {file} (p : OriginalBody file) (scope before stop) :
    p.actual (.tail stop) scope before = p.actual (.tailModel stop) scope before := by
  change p.nativeRead ⟨.tail stop, scope, before⟩ = _
  rw [p.nativeRead_eq]
  exact below_stage (by simp [Routine.nativeRank])

theorem OriginalBody.tail_model_equation {file} (p : OriginalBody file) {scope before}
    (place : p.Local scope) (entry : p.Entry scope before) (stop : BodyStop) :
    p.actual (.tailModel stop) scope before = model (p.recursive p.actual) {scope, before, stop} tailModelBody := by
  let parent : Invocation := ⟨.tailModel stop, scope, before⟩
  let next := p.actual .statement scope before
  have head : below file parent p.nativeRead .statement scope before = next := below_stage (by simp [Routine.nativeRank])
  change p.nativeRead parent = _
  rw [p.nativeRead_eq]
  change model _ _ tailModelBody = model _ _ tailModelBody
  rw [tail_eq, tail_eq]
  dsimp only [OriginalBody.recursive]
  rw [head]
  by_cases advances : before.scan.position < next.scan.position
  · have source := p.actual_sound .statement scope before place entry trivial (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances))
    have lower : below file parent p.nativeRead (.tailModel stop) scope next = p.actual (.tailModel stop) scope next :=
      below_progress advances source.returned.bounded
    rw [lower]
  · have stalled := Nat.le_of_not_gt advances
    dsimp only [parent] at *
    rw [ite_eq_left stalled, ite_eq_left stalled]

theorem OriginalBody.read_equation {file} (p : OriginalBody file) {scope before}
    (place : p.Local scope) (entry : p.Entry scope before) (stop : BodyStop) :
    p.actual (.read stop) scope before = execute (p.recursive p.actual) {scope, before, stop} readFunction := by
  let parent : Invocation := ⟨.read stop, scope, before⟩
  let next := p.actual .statement scope before
  have head : below file parent p.nativeRead .statement scope before = next := below_stage (by simp [Routine.nativeRank])
  change p.nativeRead parent = _
  rw [p.nativeRead_eq]
  change execute _ _ readFunction = execute _ _ readFunction
  rw [read_eq, read_eq]
  dsimp only [OriginalBody.recursive]
  rw [head]
  by_cases rejected : next.scan.position = 0
  · rw [ite_eq_left rejected, ite_eq_left rejected]
  · have source := p.actual_sound .statement scope before place entry trivial rejected
    have lower : below file parent p.nativeRead (.tail stop) scope next = p.actual (.tail stop) scope next :=
      below_progress (source.advanced rfl) source.returned.bounded
    rw [lower]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
