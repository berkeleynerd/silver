module

public import Silver.ScalarControlApplicationFullSourceRange

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageBodies ControlBlocks
open Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

def FullPositiveBodies {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope) (parent : Nat) : Prop :=
  ∀ {before stop}, parent < before.scan.position → PhysicalEntry w p scope before →
    let after := fullBody p scope before stop true
    after.scan.position ≠ 0 → ∃ code, FullCheckedSourceTrace w p scope before after code ∧
      FullSourceBlock p scope before.allowProcedureCalls before after code

private theorem full_source_else {file p scope state parent} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p)
    (tails : FullPositiveBodies lib.toPhysicalWorkers p scope parent)
    (forward : parent ≤ state.value.scan.position) (s : PhysicalEntry lib.toPhysicalWorkers p scope state.value)
    (positive : (elseBranch (tailOf (fullScan p)) scope state).scan.position ≠ 0) :
    let out := elseBranch (tailOf (fullScan p)) scope state
    ∃ start code, start.scan.facts = state.value.scan.facts ∧ fullArmEffects start = fullArmEffects state.value ∧
      FullCheckedTrace lib.toPhysicalWorkers p (.alternative scope state) code ∧
      FullSourceBlock p scope state.value.allowProcedureCalls start out code ∧
      PhysicalEntry lib.toPhysicalWorkers p scope out ∧ out.allowProcedureCalls = state.value.allowProcedureCalls := by
  let q := fixedAfter scope.text state.value.scan.position "else" true
  by_cases missing : q = 0
  · have same : elseBranch (tailOf (fullScan p)) scope state = state.value := ite_eq_right (not_not_intro missing)
    rw [same]
    exact ⟨_, .empty, rfl, rfl, SourceTree.CheckedTrace.leaf s.workers
      (show fullSourceAlternative p scope state = _ from ite_eq_left missing),
      FullSourceBlock.empty .., s, rfl⟩
  · have equal : elseBranch (tailOf (fullScan p)) scope state =
        fullBody p scope (atPosition state.value q) .endOnly true := ite_eq_left missing
    rw [equal] at positive ⊢
    obtain ⟨opened, advanced⟩ := at_keyword s.entry "else" (by decide) missing
    have entered : PhysicalEntry lib.toPhysicalWorkers p scope (atPosition state.value q) :=
      {s with entry := opened, states := s.states.forward (Nat.le_of_lt advanced)}
    obtain ⟨c, traced, original⟩ := tails (stop := .endOnly) (Nat.lt_of_le_of_lt forward advanced) entered positive
    have native := (fullScan_result lib p ⟨.tail .endOnly true, scope, atPosition state.value q⟩
      lengths p.layout entered positive).1
    exact ⟨atPosition state.value q, c, rfl, rfl, SourceTree.CheckedTrace.follow s.workers
      (show fullSourceAlternative p scope state = _ from ite_eq_right missing) traced,
      original, native.ready, native.flag⟩

structure FullCapturedArms {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms)
    (after : ApplicationScan) (suffix : ActiveFlow) (code : Block) : Prop where
  domain : FlowDomain p scope suffix
  flag : after.allowProcedureCalls = state.value.allowProcedureCalls
  joined : after.scan.facts = prefixJoin state suffix
  reading : ∀ before out : ApplicationScan, state.value.scan.facts = before.scan.facts → out.scan.facts = suffix →
    fullArmEffects before = fullArmEffects state.value → fullArmEffects out = fullArmEffects after →
    FullSourceBlock p scope state.value.allowProcedureCalls before out code

theorem ArmWalk.full_source_blocks {file p scope state finish}
    (walk : ArmWalk (file := file) p (tailOf (fullScan p)) scope state finish)
    (lib : PhysicalLibrary) (lengths : Ordinary.PhysicalLengths p) (outer : ApplicationScan)
    (tails : FullPositiveBodies lib.toPhysicalWorkers p scope outer.scan.position) :
    ∀ {after}, Ending (tailOf (fullScan p)) scope outer finish after → outer.scan.position ≤ state.value.scan.position →
      PhysicalEntry lib.toPhysicalWorkers p scope state.value →
      ∃ suffix code, FullCheckedTrace lib.toPhysicalWorkers p (.arms scope state) code ∧
        FullCapturedArms p scope state after suffix code := by
  have standard : FullTailSound lib.toPhysicalWorkers p (tailOf (fullScan p)) scope :=
    fun {before stop required} s accepted =>
      (fullScan_result lib p ⟨.tail stop required, scope, before⟩ lengths p.layout s accepted).1
  induction walk with
  | @stop state item finish visit stopped =>
    intro after closing forward s
    obtain ⟨guard, frame, yes, falseFlow⟩ := full_visit visit s lengths standard
    have trueFlow := (Ordinary.guardNativeFlows s.entry lengths s.workers
      state.value.scan.position s.entry.started s.entry.bounded).1
    have entered : PhysicalEntry lib.toPhysicalWorkers p scope (positiveScan p scope state) :=
      {s with entry := frame.entered, states := s.states.forward (Nat.le_of_lt visit.advances), flow := trueFlow}
    obtain ⟨positive, left, yesCode⟩ := tails (stop := .arm) (Nat.lt_of_le_of_lt forward visit.advances)
      entered (by
        change (tailOf (fullScan p) scope (positiveScan p scope state) .arm true).scan.position ≠ 0
        rw [← visit.called]
        exact visit.present)
    obtain ⟨_, last⟩ := exit_done stopped
    have restored : finish.value = negativeScan item := congrArg Statement.Arms.value last
    have negative : finish.value.scan.facts = item.whenFalse := by rw [restored]; rfl
    have position : finish.value.scan.position = item.branch.scan.position := by rw [restored]; rfl
    have permission : finish.value.allowProcedureCalls = state.value.allowProcedureCalls := by
      rw [restored]
      exact yes.flag.trans (positiveScan_permission p scope state)
    have noEntry := frame.otherwise finish.value negative (position ▸ yes.ready.entry.started)
      (position ▸ yes.ready.entry.bounded)
    have reached := Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward
    have noReady : PhysicalEntry lib.toPhysicalWorkers p scope finish.value :=
      {s with entry := noEntry, states := s.states.forward (position ▸ reached), flow := negative ▸ falseFlow}
    let other := elseBranch (tailOf (fullScan p)) scope finish
    obtain ⟨start, alternative, equal, noMasks, right, no, returned, flag⟩ :=
      full_source_else lib lengths tails (Nat.le_trans forward (position ▸ reached)) noReady closing.branch
    have noRead : FullSourceBlock p scope state.value.allowProcedureCalls start other alternative := permission ▸ no
    have afterFlow : after.scan.facts = other.scan.facts.join (accumulated item) := by
      rw [closing.closing]; change other.scan.facts.join finish.yes = _; rw [congrArg Statement.Arms.yes last]
    have permitted : after.allowProcedureCalls = other.allowProcedureCalls := by rw [closing.closing]; rfl
    have node : fullSourceArms p scope state =
        some (.conditional guard (fullSourceChild p scope (positiveScan p scope state) .arm) (.alternative scope finish)) := by
      simp only [fullSourceArms, visit.read_eq, frame.read s.entry.bounded, bind, Option.bind_some, stopped]
    have yesInput : item.branch = fullBody p scope (positiveScan p scope state) .arm true := visit.called
    rw [← yesInput, positiveScan_permission] at yesCode
    refine ⟨_, _, SourceTree.CheckedTrace.conditional s.workers node left right,
      FlowDomain.join s.entry s.place (flow_domain yes.ready.entry) (flow_domain returned.entry),
      permitted.trans (flag.trans permission), afterFlow.trans (finish_join visit _), ?_⟩
    intro before out initial final initialMasks finalMasks
    have inputMasks : fullArmEffects start = fullArmEffects item.branch := noMasks.trans (by rw [restored]; rfl)
    have resultMasks : fullArmEffects after = fullArmEffects other := by rw [closing.closing]; rfl
    exact full_source_choice frame yesCode (equal.trans negative) inputMasks noRead rfl initial final
      initialMasks (finalMasks.trans resultMasks)
  | @more state item next finish visit again _ ih =>
    intro after closing forward s
    obtain ⟨guard, frame, yes, falseFlow⟩ := full_visit visit s lengths standard
    have trueFlow := (Ordinary.guardNativeFlows s.entry lengths s.workers
      state.value.scan.position s.entry.started s.entry.bounded).1
    have entered : PhysicalEntry lib.toPhysicalWorkers p scope (positiveScan p scope state) :=
      {s with entry := frame.entered, states := s.states.forward (Nat.le_of_lt visit.advances), flow := trueFlow}
    obtain ⟨positive, left, yesCode⟩ := tails (stop := .arm) (Nat.lt_of_le_of_lt forward visit.advances)
      entered (by
        change (tailOf (fullScan p) scope (positiveScan p scope state) .arm true).scan.position ≠ 0
        rw [← visit.called]
        exact visit.present)
    have yesInput : item.branch = fullBody p scope (positiveScan p scope state) .arm true := visit.called
    rw [← yesInput, positiveScan_permission] at yesCode
    obtain ⟨advance, selected⟩ := exit_continued again
    let neg := negativeScan item
    have noEntry := frame.otherwise neg rfl yes.ready.entry.started yes.ready.entry.bounded
    have afterElsif : fixedAfter scope.text neg.scan.position "elsif" true ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt advance)
    obtain ⟨opened, progress⟩ := at_keyword noEntry "elsif" (by decide) afterElsif
    have reached := Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward
    have nextEntry : p.Entry scope next.value := by rw [selected]; exact opened
    have nextForward : state.value.scan.position ≤ next.value.scan.position := by
      rw [selected]; exact Nat.le_trans reached (Nat.le_of_lt progress)
    have nextReady : PhysicalEntry lib.toPhysicalWorkers p scope next.value :=
      {s with entry := nextEntry, states := s.states.forward nextForward, flow := by rw [selected]; exact falseFlow}
    obtain ⟨rest, alternative, right, arms⟩ := ih closing (Nat.le_trans forward nextForward) nextReady
    have nextFlag : next.value.allowProcedureCalls = state.value.allowProcedureCalls := by
      rw [selected]
      exact yes.flag.trans (positiveScan_permission p scope state)
    have falseFacts : next.value.scan.facts = item.whenFalse := by rw [selected]; rfl
    let remaining := Ordinary.withFacts after rest
    have no := arms.reading next.value remaining rfl rfl rfl rfl
    rw [nextFlag] at no
    have node : fullSourceArms p scope state =
        some (.conditional guard (fullSourceChild p scope (positiveScan p scope state) .arm) (.arms scope next)) := by
      simp only [fullSourceArms, visit.read_eq, frame.read s.entry.bounded, bind, Option.bind_some, again]
    refine ⟨_, _, SourceTree.CheckedTrace.conditional s.workers node left right,
      FlowDomain.join s.entry s.place (flow_domain yes.ready.entry) arms.domain,
      arms.flag.trans nextFlag, arms.joined.trans (continue_join visit again rest), ?_⟩
    intro before out initial final initialMasks finalMasks
    have inputMasks : fullArmEffects next.value = fullArmEffects item.branch := by rw [selected]; rfl
    exact full_source_choice frame yesCode falseFacts inputMasks no rfl initial final initialMasks finalMasks

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
