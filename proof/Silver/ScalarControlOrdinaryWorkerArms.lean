module

public import Silver.ScalarControlOrdinaryPhysicalEntry

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate BodyNative ApplicationPackages ControlBlocks Initializers.MainPhysical ConditionNative.Reached

private theorem arm_workers {file} {p : OriginalBody file} {run scope before} {lib : PhysicalLibrary}
    (sound : p.SoundCalls run) (prior : WorkerCalls lib.toPhysicalWorkers p run)
    (input : PhysicalEntry lib.toPhysicalWorkers p scope before) (lengths : PhysicalLengths p)
    (word : String) (nonempty : word.toList ≠ []) (found : fixedAfter scope.text before.scan.position word true ≠ 0)
    (opening : before.scan.position < (arm (p.recursive run) scope before word).positive.scan.position)
    (advanced : before.scan.position < (arm (p.recursive run) scope before word).yes.scan.position)
    (accepted : (arm (p.recursive run) scope before word).no.scan.position ≠ 0) :
    let a := arm (p.recursive run) scope before word
    Predicate.Native.ValidFlow (p.native scope) a.joined.scan.facts ∧
      ∀ node, guardNode p (p.recursive run) scope before word = some node →
        node.Children (SourceTree.CheckedFrom (sourceStep p) (WorkerSite lib.toPhysicalWorkers p)) := by
  let a := arm (p.recursive run) scope before word
  have test : p.Entry scope a.tested := input.entry.token input.place.role nonempty found
  have branches := guardNativeFlows input.entry lengths input.workers a.tested.scan.position test.started test.bounded
  have evidence := input.entry.guard input.place.role (p.recursive run) nonempty found opening
  have yesIn : PhysicalEntry lib.toPhysicalWorkers p scope a.positive :=
    {input with entry := evidence.2.1, flow := branches.1}
  have live := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
  have earlier := sound (.read .arm) scope a.positive input.place evidence.2.1 trivial live
  have noIn : PhysicalEntry lib.toPhysicalWorkers p scope a.negative :=
    {input with entry := evidence.2.2 (Nat.le_of_lt advanced) earlier.returned.bounded, flow := branches.2}
  obtain ⟨yesFlow, yes⟩ := prior (.read .arm) scope a.positive yesIn trivial live
  obtain ⟨noFlow, no⟩ := prior .alternative scope a.negative noIn trivial accepted
  refine ⟨Predicate.Native.ValidFlow.join input.context.base noFlow yesFlow, ?_⟩
  intro node selected
  unfold guardNode at selected
  dsimp only at selected
  obtain ⟨_, _, present⟩ := Option.bind_eq_some_iff.mp selected
  cases Option.some.inj present
  exact ⟨yes, no⟩

theorem worker_conditional {file} {p : OriginalBody file} {run scope before} {lib : PhysicalLibrary}
    (sound : p.SoundCalls run) (prior : WorkerCalls lib.toPhysicalWorkers p run)
    (input : PhysicalEntry lib.toPhysicalWorkers p scope before) (lengths : PhysicalLengths p)
    (node : sourceStep p ⟨.conditional, scope, before⟩ = stepWith p run .conditional scope before)
    (pick : Routine.Selected .conditional scope before)
    (success : (execute (p.recursive run) {scope, before} conditionalFunction).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p ⟨.conditional, scope, before⟩ (execute (p.recursive run) {scope, before} conditionalFunction) := by
  rw [conditional_eq] at success ⊢
  obtain ⟨openAt, yes, no, _, finish⟩ := conditional_accepted success
  obtain ⟨joined, children⟩ := arm_workers sound prior input lengths "if" (by decide) pick openAt yes no
  refine ⟨finish ▸ joined, SourceTree.check_children input.workers ?_⟩
  intro n read
  apply children n
  rw [node] at read
  simpa only [stepWith, ite_eq_right success] using read

theorem worker_alternative {file} {p : OriginalBody file} {run scope before} {lib : PhysicalLibrary}
    (sound : p.SoundCalls run) (prior : WorkerCalls lib.toPhysicalWorkers p run)
    (input : PhysicalEntry lib.toPhysicalWorkers p scope before) (lengths : PhysicalLengths p)
    (node : sourceStep p ⟨.alternative, scope, before⟩ = stepWith p run .alternative scope before)
    (success : (execute (p.recursive run) {scope, before} alternativeFunction).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p ⟨.alternative, scope, before⟩ (execute (p.recursive run) {scope, before} alternativeFunction) := by
  rw [alternative_eq] at success ⊢
  unfold alternative at success ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at success; exact False.elim (success rfl)
  rw [ite_eq_right missing] at success ⊢
  by_cases found : fixedAfter scope.text before.scan.position "elsif" true ≠ 0
  · rw [ite_eq_left found] at success ⊢
    let a := arm (p.recursive run) scope before "elsif"
    by_cases stalled : a.positive.scan.position ≤ before.scan.position
    · rw [ite_eq_left stalled] at success; exact False.elim (success rfl)
    rw [ite_eq_right stalled] at success ⊢
    by_cases still : a.yes.scan.position ≤ before.scan.position
    · rw [ite_eq_left still] at success; exact False.elim (success rfl)
    rw [ite_eq_right still] at success ⊢
    obtain ⟨flow, children⟩ := arm_workers sound prior input lengths "elsif" (by decide) found
      (Nat.lt_of_not_ge stalled) (Nat.lt_of_not_ge still) success
    refine ⟨flow, SourceTree.check_children input.workers ?_⟩
    intro n read
    apply children n
    rw [node] at read
    simpa only [stepWith, ite_eq_right missing, ite_eq_left found] using read
  rw [ite_eq_right found] at success ⊢
  by_cases otherwise : fixedAfter scope.text before.scan.position "else" true ≠ 0
  · rw [ite_eq_left otherwise] at success ⊢
    let start := token scope.text before (.word "else")
    by_cases stalled : start.scan.position ≤ before.scan.position
    · rw [ite_eq_left stalled] at success; exact False.elim (success rfl)
    rw [ite_eq_right stalled] at success ⊢
    have begin : PhysicalEntry lib.toPhysicalWorkers p scope start :=
      {input with entry := input.entry.token input.place.role (by decide : "else".toList ≠ []) otherwise}
    obtain ⟨flow, trace⟩ := prior (.read .endOnly) scope start begin trivial success
    have follow : sourceStep p ⟨.alternative, scope, before⟩ = some (.follow ⟨.read .endOnly, scope, start⟩) := by
      rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right found, ite_eq_left otherwise]; rfl
    exact ⟨flow, SourceTree.check_node input.workers follow trace⟩
  rw [ite_eq_right otherwise] at success ⊢
  by_cases ending : fixedAfter scope.text before.scan.position "end" true ≠ 0
  · rw [ite_eq_left ending]
    have done : sourceStep p ⟨.alternative, scope, before⟩ = some (.leaf .empty) := by
      rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right found, ite_eq_right otherwise, ite_eq_left ending]
    exact ⟨input.flow, SourceTree.check_node input.workers done trivial⟩
  · rw [ite_eq_right ending] at success; exact False.elim (success rfl)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
