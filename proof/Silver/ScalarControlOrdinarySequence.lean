module

public import Silver.ScalarControlOrdinaryMachine

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative Compose ApplicationPackages ControlBlocks

theorem Successor.trans {file p scope a b c} (first : Successor (file := file) p scope a b)
    (rest : Successor p scope b c) : Successor p scope a c :=
  ⟨rest.bounded, rest.facts, rest.flag.trans first.flag, Nat.le_trans first.forward rest.forward⟩

theorem OriginalBody.Reading.append {file p scope a b c}
    (first : OriginalBody.Reading (file := file) p scope a.allowProcedureCalls a b)
    (rest : p.Reading scope b.allowProcedureCalls b c) (flag : b.allowProcedureCalls = a.allowProcedureCalls) :
    p.Reading scope a.allowProcedureCalls a c := by
  obtain ⟨head, headAt, headProps⟩ := first.decoded
  obtain ⟨tail, tailAt, tailProps⟩ := rest.decoded
  rw [flag] at tailProps
  exact ⟨head.append tail, headAt.append tailAt, p.append_traits headProps tailProps⟩

theorem dispatch_result {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (localFrame : p.Local scope) (entry : p.Entry scope before)
    (accepted : (model (p.recursive run) {scope, before} dispatch).scan.position ≠ 0) :
    Result p .statement scope before (model (p.recursive run) {scope, before} dispatch) := by
  rw [dispatch_eq] at accepted ⊢
  dsimp only at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases test : fixedAfter scope.text before.scan.position "if" true ≠ 0
  · rw [ite_eq_left test] at accepted ⊢
    have child := sound .conditional scope before localFrame entry test accepted
    exact ⟨child.returned, child.advanced, child.original⟩
  rw [ite_eq_right test] at accepted ⊢
  by_cases loopFound : fixedAfter scope.text before.scan.position "for" true ≠ 0
  · rw [ite_eq_left loopFound] at accepted ⊢
    have child := sound .loopBody scope before localFrame entry loopFound accepted
    exact ⟨child.returned, child.advanced, child.original⟩
  rw [ite_eq_right loopFound] at accepted ⊢
  exact entry.basicResult localFrame accepted

theorem tail_model_result {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (localFrame : p.Local scope) (entry : p.Entry scope before) (stop : BodyStop)
    (accepted : (model (p.recursive run) {scope, before, stop} tailModelBody).scan.position ≠ 0) :
    Result p (.tailModel stop) scope before (model (p.recursive run) {scope, before, stop} tailModelBody) := by
  rw [tail_eq] at accepted ⊢
  dsimp only at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases stopped : atBodyStop scope.text before.scan.position stop = true
  · rw [ite_eq_left stopped]
    exact ⟨⟨entry.bounded, ⟨entry.compatible, entry.path⟩, rfl, Nat.le_refl _⟩,
      fun h => Bool.noConfusion h, ⟨.empty, .empty, p.empty_traits ..⟩⟩
  rw [ite_eq_right stopped] at accepted ⊢
  let next := (p.recursive run).statement scope before
  by_cases stalled : next.scan.position ≤ before.scan.position
  · rw [ite_eq_left stalled] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right stalled] at accepted ⊢
  have advance := Nat.lt_of_not_ge stalled
  have head := sound .statement scope before localFrame entry trivial (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance))
  have tail := sound (.tailModel stop) scope next localFrame (head.returned.entry localFrame entry) trivial accepted
  exact ⟨head.returned.trans tail.returned, fun h => Bool.noConfusion h, head.original.append tail.original head.returned.flag⟩

theorem read_result {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (localFrame : p.Local scope) (entry : p.Entry scope before) (stop : BodyStop)
    (accepted : (execute (p.recursive run) {scope, before, stop} readFunction).scan.position ≠ 0) :
    Result p (.read stop) scope before (execute (p.recursive run) {scope, before, stop} readFunction) := by
  rw [read_eq] at accepted ⊢
  dsimp only at accepted ⊢
  let next := (p.recursive run).statement scope before
  by_cases failed : next.scan.position = 0
  · rw [ite_eq_left failed] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right failed] at accepted ⊢
  have head := sound .statement scope before localFrame entry trivial failed
  have tail := sound (.tail stop) scope next localFrame (head.returned.entry localFrame entry) trivial accepted
  exact ⟨head.returned.trans tail.returned, fun _ => Nat.lt_of_lt_of_le (head.advanced rfl) tail.returned.forward,
    head.original.append tail.original head.returned.flag⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
