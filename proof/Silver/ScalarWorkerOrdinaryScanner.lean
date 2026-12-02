module

public import Silver.ScalarWorkerBodyFrame
public import Silver.ScalarControlOrdinaryWorkerBody

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.OrdinaryScan
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ControlNative
open ApplicationPackages ControlNative.Ordinary
open Predicate.BodyNative (conditionalFunction alternativeFunction tailModelBody readFunction)

def condition {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Ordinary.Scope) (q : Nat) (facts : ActiveFlow) :=
  (scalar w file.prefixBytes (p.native scope)).boolean scope.ctx q facts scope.catalog

noncomputable def recursive {file} (w : PhysicalWorkers) (p : OriginalBody file) (run : BodyReader) : Ordinary.Calls :=
  {p.recursive run with condition := condition w p, basic := fun scope before => basicRead w (p.site scope before)}

noncomputable def transition {file} (w : PhysicalWorkers) (p : OriginalBody file) (run : BodyReader) : BodyReader :=
  fun routine scope before =>
    let calls := recursive w p run
    match routine with
    | .statement => Ordinary.model calls {scope, before} dispatch
    | .loopBody => loopStatement w (p.native scope) .ordinary (p.loopSite scope before) (loopChildren run scope)
    | .conditional => execute calls {scope, before} conditionalFunction
    | .alternative => execute calls {scope, before} alternativeFunction
    | .tailModel stop => Ordinary.model calls {scope, before, stop} tailModelBody
    | .tail stop => run (.tailModel stop) scope before
    | .read stop => execute calls {scope, before, stop} readFunction

/-- The original ordinary scanner's seven native variants rank all recursive
calls. Each basic, guard and counted-bound callee is selected from the same
worker family and the current full native body context. -/
noncomputable def read {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : Invocation) : ApplicationScan :=
  transition w p (fun routine scope before =>
    let child : Invocation := ⟨routine, scope, before⟩
    if child.weight file < site.weight file then read w p child else Basic.invalid before)
    site.routine site.scope site.before
termination_by site.weight file

theorem read_eq {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : Invocation) :
    read w p site = transition w p (below file site (read w p)) site.routine site.scope site.before := by
  rw [read]
  rfl

private def Matches {file} (w : PhysicalWorkers) (p : OriginalBody file) (actual reference : BodyReader) : Prop :=
  ∀ routine scope before, PhysicalEntry w p scope before → routine.Selected scope before →
    actual routine scope before = reference routine scope before

private theorem nextEntry {file w p reference scope before}
    (sound : OriginalBody.SoundCalls (file := file) p reference) (valid : WorkerCalls w p reference)
    (s : PhysicalEntry w p scope before) (present : (reference .statement scope before).scan.position ≠ 0) :
    PhysicalEntry w p scope (reference .statement scope before) :=
  {s with
    entry := (sound .statement scope before s.place s.entry trivial present).returned.entry s.place s.entry
    flow := (valid .statement scope before s trivial present).1}

private def armOutput (before : ApplicationScan) (finish : ApplicationScan → ApplicationScan) (a : Arm) : ApplicationScan :=
  if a.positive.scan.position ≤ before.scan.position then Basic.invalid before
  else if a.yes.scan.position ≤ before.scan.position then Basic.invalid before else finish a.joined

private theorem arm_output {file : OriginalFile} {p : OriginalBody file} {scope before actual reference}
    (lib : PhysicalLibrary) (lengths : PhysicalLengths p) (sound : p.SoundCalls reference)
    (prior : Matches lib.toPhysicalWorkers p actual reference) (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (word : String) (nonempty : word.toList ≠ []) (found : fixedAfter scope.text before.scan.position word true ≠ 0)
    (finish : ApplicationScan → ApplicationScan) :
    armOutput before finish (arm (recursive lib.toPhysicalWorkers p actual) scope before word) =
      armOutput before finish (arm (p.recursive reference) scope before word) := by
  let x := arm (recursive lib.toPhysicalWorkers p actual) scope before word
  let a := arm (p.recursive reference) scope before word
  have tested := s.entry.token s.place.role nonempty found
  have conditionEq : x.condition = a.condition := guard_from_frame p scope before.scan.facts s.workers
    s.entry.model lengths a.tested.scan.position tested.started tested.bounded
  have positiveEq : x.positive = a.positive := congrArg (Guard.branch scope.text a.tested) conditionEq
  change (if x.positive.scan.position ≤ before.scan.position then _ else _) =
    (if a.positive.scan.position ≤ before.scan.position then _ else _)
  rw [positiveEq]
  split
  · rfl
  rename_i opened
  have branches := guardNativeFlows s.entry lengths s.workers a.tested.scan.position tested.started tested.bounded
  have evidence := s.entry.guard s.place.role (p.recursive reference) nonempty found (Nat.lt_of_not_ge opened)
  have yesIn : PhysicalEntry lib.toPhysicalWorkers p scope a.positive := {s with entry := evidence.2.1, flow := branches.1}
  have yesEq : x.yes = a.yes := by
    change actual (.read .arm) scope x.positive = reference (.read .arm) scope a.positive
    rw [positiveEq]
    exact prior _ _ _ yesIn trivial
  change (if x.yes.scan.position ≤ before.scan.position then _ else _) =
    (if a.yes.scan.position ≤ before.scan.position then _ else _)
  rw [yesEq]
  split
  · rfl
  rename_i progressed
  have advanced := Nat.lt_of_not_ge progressed
  have live := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
  have earlier := sound (.read .arm) scope a.positive s.place evidence.2.1 trivial live
  have noIn : PhysicalEntry lib.toPhysicalWorkers p scope a.negative :=
    {s with entry := evidence.2.2 (Nat.le_of_lt advanced) earlier.returned.bounded, flow := branches.2}
  have negativeEq : x.negative = a.negative := by
    change Guard.negative x.yes x.condition = Guard.negative a.yes a.condition
    rw [yesEq, conditionEq]
  have noEq : x.no = a.no := by
    change actual .alternative scope x.negative = reference .alternative scope a.negative
    rw [negativeEq]
    exact prior _ _ _ noIn trivial
  change finish (withFacts x.no (x.no.scan.facts.join x.yes.scan.facts)) =
    finish (withFacts a.no (a.no.scan.facts.join a.yes.scan.facts))
  rw [noEq, yesEq]

private theorem loop_output {file : OriginalFile} {p : OriginalBody file} {scope before actual reference}
    (lib : PhysicalLibrary) (lengths : PhysicalLengths p) (prior : Matches lib.toPhysicalWorkers p actual reference)
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before) :
    loopStatement lib.toPhysicalWorkers (p.native scope) .ordinary (p.loopSite scope before) (loopChildren actual scope) =
      Loop.statement .ordinary (p.loopSite scope before) (loopChildren reference scope) := by
  let site := p.loopSite scope before
  unfold loopStatement Loop.statement
  rw [loop_from_frame site (p.native scope) s.workers s.entry.model (lengths _) s.entry.started s.entry.bounded]
  cases opened : Loop.read .ordinary site with
  | none => rfl
  | some r =>
    obtain ⟨_, chosen, checked, allowed, _, _, frame⟩ :=
      s.entry.loopEntryFrame opened (s.place.flow _) (s.place.lengths _)
    have typed := chosen.workerBounds allowed s.entry.model (lengths _) s.workers s.entry.arrays
      s.entry.started s.entry.bounded
    let inner := p.innerScope scope before r
    have entered : p.Entry inner (site.enter r) := frame p.layout
      (s.entry.loopCaller s.place.role s.place.states (site.binder_after allowed s.entry.bounded))
    have ready : PhysicalEntry lib.toPhysicalWorkers p inner (site.enter r) :=
      ⟨s.place.inner before r, entered, s.family, site.inner_valid (c := p.native scope) s.entry.model s.context allowed typed,
        checked.enter_validFlow (c := p.native scope) s.entry.model s.context s.flow typed⟩
    let finish := fun inside : ApplicationScan =>
      if !Loop.childAllowed before inside .ordinary then Basic.invalid before else
      let after := Loop.ending site r inside
      if after.scan.position ≤ before.scan.position ∨ !Loop.outerAllowed (loopChildren reference scope) site.ctx after
      then Basic.invalid before else after
    exact congrArg finish (prior (.read .endOnly) inner (site.enter r) ready trivial)

private theorem transition_equal {file : OriginalFile} (p : OriginalBody file) (lib : PhysicalLibrary)
    (lengths : PhysicalLengths p) {actual reference : BodyReader}
    (sound : p.SoundCalls reference) (valid : WorkerCalls lib.toPhysicalWorkers p reference)
    (prior : Matches lib.toPhysicalWorkers p actual reference) {routine scope before}
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before) (pick : routine.Selected scope before) :
    transition lib.toPhysicalWorkers p actual routine scope before = p.transition reference routine scope before := by
  cases routine with
  | statement =>
    dsimp only [transition, OriginalBody.transition]
    simp only [dispatch_eq, recursive, OriginalBody.recursive]
    split
    · rfl
    split
    · exact prior .conditional scope before s ‹_›
    split
    · exact prior .loopBody scope before s ‹_›
    · have model := s.entry.scalarFlow
      rw [← s.entry.model] at model
      exact basic_from_frame (p.site scope before) s.workers model (lengths _) s.entry.started s.entry.bounded
  | loopBody => exact loop_output lib lengths prior s
  | conditional =>
    dsimp only [transition, OriginalBody.transition]
    simp only [conditional_eq]
    exact arm_output lib lengths sound prior s "if" (by decide) pick (fun joined =>
      let result := close scope.text joined "if"
      if result.scan.position ≤ before.scan.position then Basic.invalid before else result)
  | alternative =>
    dsimp only [transition, OriginalBody.transition]
    simp only [alternative_eq, alternative]
    split
    · rfl
    split
    · exact arm_output lib lengths sound prior s "elsif" (by decide) ‹_› id
    split
    · rename_i found
      let start := token scope.text before (.word "else")
      split
      · rfl
      · have entry : PhysicalEntry lib.toPhysicalWorkers p scope start :=
          {s with entry := s.entry.token s.place.role (by decide : "else".toList ≠ []) found}
        exact prior (.read .endOnly) scope start entry trivial
    · rfl
  | tail stop => exact prior (.tailModel stop) scope before s trivial
  | tailModel stop =>
    dsimp only [transition, OriginalBody.transition]
    simp only [tail_eq, recursive, OriginalBody.recursive]
    rw [prior .statement scope before s trivial]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · rename_i moved
      exact prior (.tailModel stop) _ _ (nextEntry sound valid s (Nat.ne_of_gt
        (Nat.zero_lt_of_lt (Nat.lt_of_not_ge moved)))) trivial
  | read stop =>
    dsimp only [transition, OriginalBody.transition]
    simp only [Ordinary.read_eq, recursive, OriginalBody.recursive]
    rw [prior .statement scope before s trivial]
    split
    · rfl
    · exact prior (.tail stop) _ _ (nextEntry sound valid s ‹_›) trivial

/-- Full return agreement at every entered source invocation, including a
failed dispatch, operand, child or closing delimiter. -/
theorem read_equal {file : OriginalFile} (lib : PhysicalLibrary) (p : OriginalBody file)
    (lengths : PhysicalLengths p) (site : Invocation)
    (entry : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before)
    (pick : site.routine.Selected site.scope site.before) :
    read lib.toPhysicalWorkers p site = p.nativeRead site := by
  rw [read_eq, p.nativeRead_eq]
  let reference := below file site p.nativeRead
  have sound : p.SoundCalls reference := by
    intro routine scope before place legal selected accepted
    let child : Invocation := ⟨routine, scope, before⟩
    by_cases earlier : child.weight file < site.weight file
    · have eqn : reference routine scope before = p.nativeRead child := ite_eq_left earlier
      rw [eqn] at accepted ⊢
      exact p.native_result child place legal selected accepted
    · have eqn : reference routine scope before = Basic.invalid before := ite_eq_right earlier
      exact False.elim (accepted (congrArg (fun scan : ApplicationScan => scan.scan.position) eqn))
  have valid : WorkerCalls lib.toPhysicalWorkers p reference := by
    intro routine scope before ready selected accepted
    let child : Invocation := ⟨routine, scope, before⟩
    by_cases earlier : child.weight file < site.weight file
    · have eqn : reference routine scope before = p.nativeRead child := ite_eq_left earlier
      rw [eqn] at accepted ⊢
      exact native_workers p child lib lengths ready selected accepted
    · have eqn : reference routine scope before = Basic.invalid before := ite_eq_right earlier
      exact False.elim (accepted (congrArg (fun scan : ApplicationScan => scan.scan.position) eqn))
  apply transition_equal p lib lengths sound valid _ entry pick
  intro routine scope before ready selected
  let child : Invocation := ⟨routine, scope, before⟩
  by_cases earlier : child.weight file < site.weight file
  · exact (ite_eq_left earlier).trans ((read_equal lib p lengths child ready selected).trans (ite_eq_left earlier).symm)
  · exact (ite_eq_right earlier).trans (ite_eq_right earlier).symm
termination_by site.weight file

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.OrdinaryScan
