module

public import Silver.ScalarControlOrdinarySequence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate Compose BodyNative ApplicationPackages ControlBlocks

structure CheckedArm {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) (a : Arm) : Prop where
  returned : Successor p scope before a.joined
  reading : ∀ finish : ApplicationScan, branchState finish = branchState a.joined →
    p.Reading scope before.allowProcedureCalls before finish

theorem checked_arm {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (localFrame : p.Local scope) (entry : p.Entry scope before) (keyword : String) (nonempty : keyword.toList ≠ [])
    (found : fixedAfter scope.text before.scan.position keyword true ≠ 0)
    (opened : before.scan.position < (arm (p.recursive run) scope before keyword).positive.scan.position)
    (advanced : before.scan.position < (arm (p.recursive run) scope before keyword).yes.scan.position)
    (positive : (arm (p.recursive run) scope before keyword).no.scan.position ≠ 0) :
    CheckedArm p scope before (arm (p.recursive run) scope before keyword) := by
  let a := arm (p.recursive run) scope before keyword
  have original : p.Effects scope before a := entry.guard localFrame.role (p.recursive run) nonempty found opened
  have yes : Result p (.read .arm) scope a.positive a.yes :=
    sound (.read .arm) scope a.positive localFrame original.2.1 trivial (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced))
  have no := sound .alternative scope a.negative localFrame (original.2.2 (Nat.le_of_lt advanced) yes.returned.bounded) trivial positive
  have flag : a.negative.allowProcedureCalls = before.allowProcedureCalls := yes.returned.flag
  obtain ⟨start, equal, alternative⟩ := no.original
  rw [flag] at alternative
  have yesRead : p.Reading scope before.allowProcedureCalls a.positive a.yes := yes.original
  have noRead : ∃ start, branchState start = branchState a.negative ∧ p.Reading scope before.allowProcedureCalls start a.no :=
    ⟨start, equal, alternative⟩
  refine ⟨⟨no.returned.bounded, ?_, no.returned.flag.trans flag, Nat.le_trans (Nat.le_of_lt advanced) no.returned.forward⟩, ?_⟩
  · exact ⟨joined_compatible entry.ready.scalars no.returned.facts.cells yes.returned.facts.cells,
      PathFacts.Context.join_bounded no.returned.facts.path yes.returned.facts.path⟩
  · intro final same
    exact Arm.composed original.1 rfl rfl yesRead noRead same (fun guard _ _ => p.choice_traits guard)

theorem conditional_result {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (localFrame : p.Local scope) (entry : p.Entry scope before) (selected : Routine.Selected .conditional scope before)
    (accepted : (execute (p.recursive run) {scope, before} conditionalFunction).scan.position ≠ 0) :
    Result p .conditional scope before (execute (p.recursive run) {scope, before} conditionalFunction) := by
  rw [conditional_eq] at accepted ⊢
  obtain ⟨opening, yes, no, advance, result⟩ := conditional_accepted accepted
  have info := checked_arm sound localFrame entry "if" (by decide) selected opening yes no
  rw [result]
  exact ⟨⟨by rw [entry.text]; exact fixedAfter_result_bound _ _ ";" false (by decide),
    info.returned.facts, info.returned.flag, Nat.le_of_lt advance⟩, fun _ => advance, info.reading _ rfl⟩

theorem alternative_result {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (localFrame : p.Local scope) (entry : p.Entry scope before)
    (accepted : (execute (p.recursive run) {scope, before} alternativeFunction).scan.position ≠ 0) :
    Result p .alternative scope before (execute (p.recursive run) {scope, before} alternativeFunction) := by
  rw [alternative_eq] at accepted ⊢
  unfold alternative at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases found : fixedAfter scope.text before.scan.position "elsif" true ≠ 0
  · rw [ite_eq_left found] at accepted ⊢
    let a := arm (p.recursive run) scope before "elsif"
    by_cases stalled : a.positive.scan.position ≤ before.scan.position
    · rw [ite_eq_left stalled] at accepted
      exact False.elim (accepted rfl)
    rw [ite_eq_right stalled] at accepted ⊢
    by_cases still : a.yes.scan.position ≤ before.scan.position
    · rw [ite_eq_left still] at accepted
      exact False.elim (accepted rfl)
    rw [ite_eq_right still] at accepted ⊢
    have info := checked_arm sound localFrame entry "elsif" (by decide) found (Nat.lt_of_not_ge stalled)
      (Nat.lt_of_not_ge still) accepted
    exact ⟨info.returned, fun h => Bool.noConfusion h, before, rfl, info.reading _ rfl⟩
  rw [ite_eq_right found] at accepted ⊢
  by_cases otherwise : fixedAfter scope.text before.scan.position "else" true ≠ 0
  · rw [ite_eq_left otherwise] at accepted ⊢
    let start := token scope.text before (.word "else")
    by_cases stalled : start.scan.position ≤ before.scan.position
    · rw [ite_eq_left stalled] at accepted
      exact False.elim (accepted rfl)
    rw [ite_eq_right stalled] at accepted ⊢
    have entryAt : p.Entry scope start := entry.token localFrame.role (by decide : "else".toList ≠ []) otherwise
    have body := sound (.read .endOnly) scope start localFrame entryAt trivial accepted
    exact ⟨⟨body.returned.bounded, body.returned.facts, body.returned.flag,
      Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge stalled)) body.returned.forward⟩,
      fun h => Bool.noConfusion h, start, rfl, body.original⟩
  rw [ite_eq_right otherwise] at accepted ⊢
  by_cases ending : fixedAfter scope.text before.scan.position "end" true ≠ 0
  · rw [ite_eq_left ending]
    exact ⟨⟨entry.bounded, ⟨entry.compatible, entry.path⟩, rfl, Nat.le_refl _⟩,
      fun h => Bool.noConfusion h, before, rfl, ⟨.empty, .empty, p.empty_traits ..⟩⟩
  · rw [ite_eq_right ending] at accepted
    exact False.elim (accepted rfl)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
