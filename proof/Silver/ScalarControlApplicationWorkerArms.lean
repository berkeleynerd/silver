module

public import Silver.ScalarControlApplicationWorkerRange

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate ApplicationPackages ApplicationPackageBodies Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

def PositiveWorkers {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope) (parent : Nat) : Prop :=
  ∀ {before stop}, parent < before.scan.position → PhysicalEntry w p scope before →
    let out := body p scope before stop true
    out.scan.position ≠ 0 → ReturnedWorkers w p (sourceChild p scope before stop) out

private theorem joinedValid {text c a b} (ctx : Predicate.Native.ValidContext text c)
    (left : Predicate.Native.ValidFlow c a) (right : Predicate.Native.ValidFlow c b) :
    Predicate.Native.ValidFlow c (a.join b) :=
  ⟨PathFacts.Context.join_bounded left.1 right.1, ScalarMetadata.FlowReady.join_context ctx.base left.2 right.2⟩

private theorem worker_else {file w p scope state parent} (s : PhysicalEntry (file := file) w p scope state.value)
    (tails : PositiveWorkers w p scope parent) (forward : parent ≤ state.value.scan.position)
    (positive : (elseBranch (tailOf (scan p)) scope state).scan.position ≠ 0) :
    ReturnedWorkers w p (.alternative scope state) (elseBranch (tailOf (scan p)) scope state) := by
  let q := fixedAfter scope.text state.value.scan.position "else" true
  by_cases missing : q = 0
  · have same : elseBranch (tailOf (scan p)) scope state = state.value := ite_eq_right (not_not_intro missing)
    rw [same]
    exact ⟨s.flow, SourceTree.check_node (step := sourceStep p) (key := .alternative scope state) s.workers
      (show sourceAlternative p scope state = _ from ite_eq_left missing) trivial⟩
  · have equal : elseBranch (tailOf (scan p)) scope state =
        body p scope (atPosition state.value q) .endOnly true := ite_eq_left missing
    rw [equal] at positive ⊢
    obtain ⟨opened, advanced⟩ := at_keyword s.entry "else" (by decide) missing
    have entry : PhysicalEntry w p scope (atPosition state.value q) :=
      {s with entry := opened, states := s.states.forward (Nat.le_of_lt advanced)}
    obtain ⟨last, checked⟩ := tails (stop := .endOnly) (Nat.lt_of_le_of_lt forward advanced) entry positive
    exact ⟨last, SourceTree.check_node (step := sourceStep p) (key := .alternative scope state) s.workers
      (show sourceAlternative p scope state = _ from ite_eq_right missing) checked⟩

private theorem Visit.workers {file p scope state item parent} {lib : PhysicalLibrary}
    (visit : Visit (file := file) p (tailOf (scan p)) scope state item)
    (s : PhysicalEntry lib.toPhysicalWorkers p scope state.value) (lengths : Ordinary.PhysicalLengths p)
    (tails : PositiveWorkers lib.toPhysicalWorkers p scope parent) (forward : parent ≤ state.value.scan.position)
    (prior : state.haveYes = true → Predicate.Native.ValidFlow (p.native scope) state.yes) :
    ∃ guard, GuardFrames p scope state item guard ∧ Success p scope (positiveScan p scope state) item.branch ∧
      Predicate.Native.ValidFlow (p.native scope) item.whenFalse ∧ Predicate.Native.ValidFlow (p.native scope) (accumulated item) ∧
      SourceTree.CheckedFrom (sourceStep p) (WorkerSite lib.toPhysicalWorkers p) (sourceChild p scope (positiveScan p scope state) .arm) := by
  obtain ⟨guard, frame, yes⟩ := visit.positive_body s.place s.entry s.states
    (fun e earlier ok => (body_reading p s.place e earlier ok).1)
  obtain ⟨trueFlow, falseFlow⟩ := Ordinary.guardNativeFlows s.entry lengths s.workers
    state.value.scan.position s.entry.started s.entry.bounded
  have entry : PhysicalEntry lib.toPhysicalWorkers p scope (positiveScan p scope state) :=
    {s with entry := frame.entered, states := s.states.forward (Nat.le_of_lt visit.advances), flow := trueFlow}
  have positive : (tailOf (scan p) scope (positiveScan p scope state) .arm true).scan.position ≠ 0 :=
    visit.called ▸ visit.present
  obtain ⟨branchFlow, checked⟩ := tails (stop := .arm) (Nat.lt_of_le_of_lt forward visit.advances) entry positive
  have value : Predicate.Native.ValidFlow (p.native scope) item.branch.scan.facts := visit.called ▸ branchFlow
  refine ⟨guard, frame, yes, visit.otherwise ▸ falseFlow, ?_, checked⟩
  unfold accumulated
  split
  · rename_i somePrior
    rw [visit.prior.1]
    exact joinedValid s.context (prior (visit.prior.2 ▸ somePrior)) value
  · exact value

theorem ArmWalk.physicalWorkers {file p scope state finish} {lib : PhysicalLibrary}
    (walk : ArmWalk (file := file) p (tailOf (scan p)) scope state finish)
    (lengths : Ordinary.PhysicalLengths p) (outer : ApplicationScan)
    (tails : PositiveWorkers lib.toPhysicalWorkers p scope outer.scan.position) :
    ∀ {after}, Ending (tailOf (scan p)) scope outer finish after → outer.scan.position ≤ state.value.scan.position →
      PhysicalEntry lib.toPhysicalWorkers p scope state.value →
      (state.haveYes = true → Predicate.Native.ValidFlow (p.native scope) state.yes) →
      ReturnedWorkers lib.toPhysicalWorkers p (.arms scope state) after := by
  induction walk with
  | @stop state item finish visit stopped =>
    intro after closing forward s prior
    obtain ⟨guard, frame, yes, negative, acc, left⟩ := visit.workers s lengths tails forward prior
    obtain ⟨_, last⟩ := exit_done stopped
    have restored : finish.value = negativeScan item := congrArg Statement.Arms.value last
    have neg : finish.value.scan.facts = item.whenFalse := by rw [restored]; rfl
    have position : finish.value.scan.position = item.branch.scan.position := by rw [restored]; rfl
    have advanced := Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward
    have entry : PhysicalEntry lib.toPhysicalWorkers p scope finish.value :=
      {s with entry := frame.otherwise _ neg (position ▸ yes.entry.started) (position ▸ yes.entry.bounded),
              states := s.states.forward (position ▸ advanced), flow := neg ▸ negative}
    obtain ⟨flow, right⟩ := worker_else entry tails (Nat.le_trans forward (position ▸ advanced)) closing.branch
    have node : sourceStep p (.arms scope state) = some (.conditional guard (sourceChild p scope (positiveScan p scope state) .arm)
        (.alternative scope finish)) := by
      change sourceArms p scope state = _
      simp only [sourceArms, visit.read_eq, frame.read s.entry.bounded, bind, Option.bind_some, stopped]
    refine ⟨?_, SourceTree.check_node (step := sourceStep p) s.workers node ⟨left, right⟩⟩
    rw [closing.closing]
    exact joinedValid s.context flow (congrArg Statement.Arms.yes last ▸ acc)
  | @more state item next finish visit again _ ih =>
    intro after closing forward s prior
    obtain ⟨guard, frame, yes, negative, acc, left⟩ := visit.workers s lengths tails forward prior
    obtain ⟨advance, selected⟩ := exit_continued again
    let neg := negativeScan item
    have noEntry := frame.otherwise neg rfl yes.entry.started yes.entry.bounded
    obtain ⟨opened, progress⟩ := at_keyword noEntry "elsif" (by decide) (Nat.ne_of_gt (Nat.zero_lt_of_lt advance))
    have advanced : state.value.scan.position ≤ next.value.scan.position := by
      rw [selected]
      exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward) (Nat.le_of_lt progress)
    have entry : PhysicalEntry lib.toPhysicalWorkers p scope next.value :=
      {s with entry := by rw [selected]; exact opened, states := s.states.forward advanced, flow := by rw [selected]; exact negative}
    have pending : next.haveYes = true → Predicate.Native.ValidFlow (p.native scope) next.yes := by
      rw [selected]; exact fun _ => acc
    obtain ⟨result, right⟩ := ih closing (Nat.le_trans forward advanced) entry pending
    have node : sourceStep p (.arms scope state) = some (.conditional guard (sourceChild p scope (positiveScan p scope state) .arm)
        (.arms scope next)) := by
      change sourceArms p scope state = _
      simp only [sourceArms, visit.read_eq, frame.read s.entry.bounded, bind, Option.bind_some, again]
    exact ⟨result, SourceTree.check_node (step := sourceStep p) s.workers node ⟨left, right⟩⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
