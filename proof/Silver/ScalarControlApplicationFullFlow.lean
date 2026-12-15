module

public import Silver.ScalarControlApplicationFullBasicFlow
public import Silver.ScalarControlApplicationFullStatement
public import Silver.ScalarControlApplicationPhysicalBody

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageBodies
open Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

/-- Native reader preservation for the current complete wrapper. This does
not assert that its new protected leaves are old fallback source trees. -/
structure FullSuccess {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope)
    (before after : ApplicationScan) : Prop where
  ready : PhysicalEntry w p scope after
  flag : after.allowProcedureCalls = before.allowProcedureCalls
  forward : before.scan.position ≤ after.scan.position

def FullTailSound {file} (w : PhysicalWorkers) (p : OriginalBody file) (child : Tail) (scope : Scope) : Prop :=
  ∀ {before stop required}, PhysicalEntry w p scope before →
    (child scope before stop required).scan.position ≠ 0 →
    FullSuccess w p scope before (child scope before stop required)

theorem full_basic_flow {file p scope before} {w : PhysicalWorkers}
    (s : PhysicalEntry (file := file) w p scope before)
    (accepted : (Packages.ProtectedObjects.ApplicationBasic.read (p.site scope before)).scan.position ≠ 0) :
    FullSuccess w p scope before (Packages.ProtectedObjects.ApplicationBasic.read (p.site scope before)) ∧
      before.scan.position < (Packages.ProtectedObjects.ApplicationBasic.read (p.site scope before)).scan.position := by
  obtain ⟨entry, flow, flag, advanced⟩ := full_basic_result s.entry s.context s.flow accepted
  exact ⟨⟨{s with entry, states := s.states.forward (Nat.le_of_lt advanced), flow}, flag,
    Nat.le_of_lt advanced⟩, advanced⟩

private theorem joined_flow {text c a b} (ctx : Predicate.Native.ValidContext text c)
    (one : Predicate.Native.ValidFlow c a) (two : Predicate.Native.ValidFlow c b) :
    Predicate.Native.ValidFlow c (a.join b) :=
  ⟨PathFacts.Context.join_bounded one.1 two.1, ScalarMetadata.FlowReady.join_context ctx.base one.2 two.2⟩

theorem full_else {file w p child scope state}
    (tails : FullTailSound (file := file) w p child scope)
    (s : PhysicalEntry w p scope state.value)
    (positive : (elseBranch child scope state).scan.position ≠ 0) :
    FullSuccess w p scope state.value (elseBranch child scope state) := by
  unfold elseBranch at positive ⊢
  dsimp only at positive ⊢
  split at positive
  · rename_i present
    rw [ite_eq_left present]
    obtain ⟨entry, advanced⟩ := at_keyword s.entry "else" (by decide) present
    have next := tails {s with entry, states := s.states.forward (Nat.le_of_lt advanced)} positive
    exact ⟨next.ready, next.flag, Nat.le_trans (Nat.le_of_lt advanced) next.forward⟩
  · rename_i absent
    rw [ite_eq_right absent]
    exact ⟨s, rfl, Nat.le_refl _⟩

theorem full_visit {file p child scope state item} {lib : PhysicalLibrary}
    (visit : Visit (file := file) p child scope state item)
    (s : PhysicalEntry lib.toPhysicalWorkers p scope state.value) (lengths : Ordinary.PhysicalLengths p)
    (tails : FullTailSound lib.toPhysicalWorkers p child scope) :
    ∃ guard, GuardFrames p scope state item guard ∧
      FullSuccess lib.toPhysicalWorkers p scope (positiveScan p scope state) item.branch ∧
      Predicate.Native.ValidFlow (p.native scope) item.whenFalse := by
  obtain ⟨guard, frame⟩ := visit.guard s.place s.entry
  obtain ⟨trueFlow, falseFlow⟩ := Ordinary.guardNativeFlows s.entry lengths s.workers
    state.value.scan.position s.entry.started s.entry.bounded
  have yes := tails (stop := .arm) (required := true)
    {s with entry := frame.entered, states := s.states.forward (Nat.le_of_lt visit.advances), flow := trueFlow}
    (visit.called ▸ visit.present)
  rw [← visit.called] at yes
  exact ⟨guard, frame, yes, visit.otherwise ▸ falseFlow⟩

private structure FullArms {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms)
    (after : ApplicationScan) (suffix : ActiveFlow) : Prop where
  domain : FlowDomain p scope suffix
  flow : Predicate.Native.ValidFlow (p.native scope) suffix
  flag : after.allowProcedureCalls = state.value.allowProcedureCalls
  joined : after.scan.facts = prefixJoin state suffix

private theorem full_arms {file p child scope state finish} {lib : PhysicalLibrary}
    (walk : ArmWalk (file := file) p child scope state finish)
    (lengths : Ordinary.PhysicalLengths p)
    (tails : FullTailSound lib.toPhysicalWorkers p child scope) (outer : ApplicationScan) :
    ∀ {after}, Ending child scope outer finish after →
      PhysicalEntry lib.toPhysicalWorkers p scope state.value →
      ∃ suffix, FullArms p scope state after suffix := by
  induction walk with
  | @stop state item finish visit stopped =>
    intro after closing s
    obtain ⟨guard, frame, yes, falseFlow⟩ := full_visit visit s lengths tails
    obtain ⟨_, last⟩ := exit_done stopped
    have restored : finish.value = negativeScan item := congrArg Statement.Arms.value last
    have negative : finish.value.scan.facts = item.whenFalse := by rw [restored]; rfl
    have position : finish.value.scan.position = item.branch.scan.position := by rw [restored]; rfl
    have permission : finish.value.allowProcedureCalls = state.value.allowProcedureCalls := by
      rw [restored]
      exact yes.flag.trans (positiveScan_permission p scope state)
    have advanced := Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward
    have reset := frame.otherwise finish.value negative (position ▸ yes.ready.entry.started)
      (position ▸ yes.ready.entry.bounded)
    have noEntry : PhysicalEntry lib.toPhysicalWorkers p scope finish.value :=
      {s with entry := reset, states := s.states.forward (position ▸ advanced), flow := negative ▸ falseFlow}
    have no := full_else tails noEntry closing.branch
    let other := elseBranch child scope finish
    have afterFlow : after.scan.facts = other.scan.facts.join (accumulated item) := by
      rw [closing.closing]
      change other.scan.facts.join finish.yes = _
      rw [congrArg Statement.Arms.yes last]
    have permitted : after.allowProcedureCalls = other.allowProcedureCalls := by rw [closing.closing]; rfl
    exact ⟨item.branch.scan.facts.join other.scan.facts,
      FlowDomain.join s.entry s.place (flow_domain yes.ready.entry) (flow_domain no.ready.entry),
      joined_flow s.context yes.ready.flow no.ready.flow,
      permitted.trans (no.flag.trans permission), afterFlow.trans (finish_join visit _)⟩
  | @more state item next finish visit again _ ih =>
    intro after closing s
    obtain ⟨guard, frame, yes, falseFlow⟩ := full_visit visit s lengths tails
    obtain ⟨advance, selected⟩ := exit_continued again
    let neg := negativeScan item
    have noEntry := frame.otherwise neg rfl yes.ready.entry.started yes.ready.entry.bounded
    obtain ⟨opened, progress⟩ := at_keyword noEntry "elsif" (by decide) (Nat.ne_of_gt (Nat.zero_lt_of_lt advance))
    have advanced : state.value.scan.position ≤ next.value.scan.position := by
      rw [selected]
      exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward) (Nat.le_of_lt progress)
    have entered : p.Entry scope next.value := by rw [selected]; exact opened
    have flowed : Predicate.Native.ValidFlow (p.native scope) next.value.scan.facts := by rw [selected]; exact falseFlow
    have nextEntry : PhysicalEntry lib.toPhysicalWorkers p scope next.value :=
      {s with entry := entered, states := s.states.forward advanced, flow := flowed}
    obtain ⟨rest, arms⟩ := ih closing nextEntry
    have nextFlag : next.value.allowProcedureCalls = state.value.allowProcedureCalls := by
      rw [selected]
      exact yes.flag.trans (positiveScan_permission p scope state)
    exact ⟨item.branch.scan.facts.join rest,
      FlowDomain.join s.entry s.place (flow_domain yes.ready.entry) arms.domain,
      joined_flow s.context yes.ready.flow arms.flow,
      arms.flag.trans nextFlag, arms.joined.trans (continue_join visit again rest)⟩

/-- Every IF/ELSIF/ELSE visit accepts the complete child result, retaining
private-cell domains and native scalar flow without a fallback-body premise. -/
theorem full_conditional_flow {file p child scope before} {lib : PhysicalLibrary}
    (s : PhysicalEntry (file := file) lib.toPhysicalWorkers p scope before)
    (lengths : Ordinary.PhysicalLengths p)
    (tails : FullTailSound lib.toPhysicalWorkers p child scope)
    (opening : Keyword.conditional.after scope before ≠ 0)
    (accepted : (conditional p child scope before).scan.position ≠ 0) :
    FullSuccess lib.toPhysicalWorkers p scope before (conditional p child scope before) ∧
      before.scan.position < (conditional p child scope before).scan.position := by
  let first := firstArm scope before
  let output := conditional p child scope before
  obtain ⟨finish, visits, closing⟩ := conditional_source accepted
  obtain ⟨entry, progress⟩ := at_keyword s.entry "if" (by decide) opening
  have initial : PhysicalEntry lib.toPhysicalWorkers p scope first.value :=
    {s with entry, states := s.states.forward (Nat.le_of_lt progress)}
  obtain ⟨suffix, result⟩ := full_arms visits lengths tails before closing initial
  have returned : output.scan.facts = suffix := result.joined
  have limit : output.scan.position ≤ file.prefixBytes.length + 1 := by
    rw [show output = conditional p child scope before from rfl, closing.closing, ← s.entry.text]
    exact fixedAfter_result_bound _ _ ";" false (by decide)
  have domain : FlowDomain p scope output.scan.facts := returned ▸ result.domain
  have next := entry_with_facts s.entry output
    (Nat.le_trans s.entry.started (Nat.le_of_lt closing.advanced)) limit domain.reader domain.hidden
  have ready : PhysicalEntry lib.toPhysicalWorkers p scope output :=
    {s with entry := next, states := s.states.forward (Nat.le_of_lt closing.advanced), flow := returned ▸ result.flow}
  exact ⟨⟨ready, result.flag, Nat.le_of_lt closing.advanced⟩, closing.advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
