module

public import Silver.ScalarControlApplicationSourceRange

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageBodies ControlBlocks
open Ordinary (OriginalBody Scope)

theorem Visit.read_eq {file p child scope state item} (v : Visit (file := file) p child scope state item) :
    readArm p child scope state = some item := by
  change (if (tested p scope state).1.after = 0 then none else
    if (positiveScan p scope state).scan.position ≤ state.value.scan.position then none else
    if (child scope (positiveScan p scope state) .arm true).scan.position = 0 then none else
    some ⟨child scope (positiveScan p scope state) .arm true, state.yes, state.haveYes,
      (tested p scope state).1.whenFalse, state.value.scan.position⟩) = some item
  rw [ite_eq_right v.condition, ite_eq_right (Nat.not_le_of_gt v.advances), ← v.called, ite_eq_right v.present,
    ← v.prior.1, ← v.prior.2, ← v.otherwise, ← v.started]

theorem GuardFrames.read {file p scope state item arm} (frame : GuardFrames (file := file) p scope state item arm)
    (bounded : state.value.scan.position ≤ file.prefixBytes.length + 1) :
    Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
      (p.sources.lengths [] scope.ctx) state.value = some arm := by
  let g := (reachedSource file scope.ctx scope.catalog ⟨0,0⟩ scope.ctx.flow (p.sources.bodies scope.catalog)
    (p.sources.lengths [] scope.ctx)).condition .allElements
  have parsed := (g.recognizes bounded).mpr frame.parsed
  have live := Nat.ne_of_gt (Nat.zero_lt_of_lt frame.source.reading.progress)
  change Control.readArm _ _ _ g _ = _
  simp only [Control.readArm, parsed, bind, Option.bind_some, ite_eq_right live, ← frame.source.input,
    ite_eq_right (Nat.not_le_of_gt frame.source.advance)]

def PositiveBodies {file} (p : OriginalBody file) (scope : Scope) (parent : Nat) : Prop :=
  ∀ {before stop}, parent < before.scan.position → p.Entry scope before → PriorStates scope before →
    let after := body p scope before stop true
    after.scan.position ≠ 0 → ∃ code, SourceTrace p scope before after code ∧
      SourceBlock p scope before.allowProcedureCalls before after code

private theorem source_else {file p scope state parent} (family : Family (file := file) p scope)
    (tails : PositiveBodies p scope parent) (forward : parent ≤ state.value.scan.position)
    (entry : p.Entry scope state.value) (states : PriorStates scope state.value)
    (positive : (elseBranch (tailOf (scan p)) scope state).scan.position ≠ 0) :
    let out := elseBranch (tailOf (scan p)) scope state
    ∃ start code, start.scan.facts = state.value.scan.facts ∧ armEffects start = armEffects state.value ∧
      SourceTree.Trace (sourceStep p) (.alternative scope state) code ∧
      SourceBlock p scope state.value.allowProcedureCalls start out code ∧ p.Entry scope out ∧
      out.allowProcedureCalls = state.value.allowProcedureCalls := by
  let q := fixedAfter scope.text state.value.scan.position "else" true
  by_cases missing : q = 0
  · have same : elseBranch (tailOf (scan p)) scope state = state.value := by
      exact ite_eq_right (not_not_intro missing)
    rw [same]
    exact ⟨_, .empty, rfl, rfl, SourceTree.Trace.leaf (show sourceAlternative p scope state = _ from ite_eq_left missing),
      SourceBlock.empty .., entry, rfl⟩
  · have equal : elseBranch (tailOf (scan p)) scope state =
        body p scope (atPosition state.value q) .endOnly true := ite_eq_left missing
    rw [equal] at positive ⊢
    obtain ⟨opened, advanced⟩ := at_keyword entry "else" (by decide) missing
    obtain ⟨c, traced, original⟩ := tails (stop := .endOnly) (Nat.lt_of_le_of_lt forward advanced) opened
      (states.forward (Nat.le_of_lt advanced)) positive
    have native := (body_reading p family opened (states.forward (Nat.le_of_lt advanced)) positive).1
    exact ⟨atPosition state.value q, c, rfl, rfl, SourceTree.Trace.follow
      (show sourceAlternative p scope state = _ from ite_eq_right missing) traced, original, native.entry, native.flag⟩

structure CapturedArms {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms)
    (after : ApplicationScan) (suffix : ActiveFlow) (code : Block) : Prop where
  domain : FlowDomain p scope suffix
  flag : after.allowProcedureCalls = state.value.allowProcedureCalls
  joined : after.scan.facts = prefixJoin state suffix
  reading : ∀ before out : ApplicationScan, state.value.scan.facts = before.scan.facts → out.scan.facts = suffix →
    armEffects before = armEffects state.value → armEffects out = armEffects after →
    SourceBlock p scope state.value.allowProcedureCalls before out code

theorem ArmWalk.source_blocks {file p scope state finish} (walk : ArmWalk (file := file) p (tailOf (scan p)) scope state finish)
    (family : Family p scope) (outer : ApplicationScan) (tails : PositiveBodies p scope outer.scan.position) :
    ∀ {after}, Ending (tailOf (scan p)) scope outer finish after → outer.scan.position ≤ state.value.scan.position →
      p.Entry scope state.value → PriorStates scope state.value →
      ∃ suffix code, SourceTree.Trace (sourceStep p) (.arms scope state) code ∧ CapturedArms p scope state after suffix code := by
  have standard : TailSound p (tailOf (scan p)) scope :=
    fun {_ _ _} e s ok => (body_reading p family e s ok).1
  induction walk with
  | @stop state item finish visit stopped =>
    intro after closing forward entry states
    obtain ⟨guard, frame, yes⟩ := visit.positive_body family entry states standard
    obtain ⟨positive, left, yesCode⟩ := tails (stop := .arm) (Nat.lt_of_le_of_lt forward visit.advances)
      frame.entered (states.forward (Nat.le_of_lt visit.advances)) (by change (tailOf (scan p) scope (positiveScan p scope state) .arm true).scan.position ≠ 0; rw [← visit.called]; exact visit.present)
    obtain ⟨_, last⟩ := exit_done stopped
    have restored : finish.value = negativeScan item := congrArg Statement.Arms.value last
    have negative : finish.value.scan.facts = item.whenFalse := by rw [restored]; rfl
    have position : finish.value.scan.position = item.branch.scan.position := by rw [restored]; rfl
    have permission : finish.value.allowProcedureCalls = state.value.allowProcedureCalls := by
      rw [restored]
      exact yes.flag.trans (positiveScan_permission p scope state)
    have noEntry := frame.otherwise finish.value negative (position ▸ yes.entry.started) (position ▸ yes.entry.bounded)
    have reached := Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward
    have noStates := states.forward (after := finish.value) (position ▸ reached)
    let other := elseBranch (tailOf (scan p)) scope finish
    obtain ⟨start, alternative, equal, noMasks, right, no, returned, flag⟩ :=
      source_else family tails (Nat.le_trans forward (position ▸ reached)) noEntry noStates closing.branch
    have noRead : SourceBlock p scope state.value.allowProcedureCalls start other alternative := permission ▸ no
    have afterFlow : after.scan.facts = other.scan.facts.join (accumulated item) := by
      rw [closing.closing]; change other.scan.facts.join finish.yes = _; rw [congrArg Statement.Arms.yes last]
    have permitted : after.allowProcedureCalls = other.allowProcedureCalls := by rw [closing.closing]; rfl
    have node : sourceArms p scope state = some (.conditional guard (sourceChild p scope (positiveScan p scope state) .arm)
        (.alternative scope finish)) := by
      simp only [sourceArms, visit.read_eq, frame.read entry.bounded, bind, Option.bind_some, stopped]
    have yesInput : item.branch = body p scope (positiveScan p scope state) .arm true := visit.called
    rw [← yesInput, positiveScan_permission] at yesCode
    refine ⟨_, _, SourceTree.Trace.conditional node left right, FlowDomain.join entry family (flow_domain yes.entry)
      (flow_domain returned), permitted.trans (flag.trans permission), afterFlow.trans (finish_join visit _), ?_⟩
    intro before out initial final initialMasks finalMasks
    have inputMasks : armEffects start = armEffects item.branch := noMasks.trans (by rw [restored]; rfl)
    have resultMasks : armEffects after = armEffects other := by rw [closing.closing]; rfl
    exact source_choice frame yesCode (equal.trans negative) inputMasks noRead rfl initial final initialMasks (finalMasks.trans resultMasks)
  | @more state item next finish visit again _ ih =>
    intro after closing forward entry states
    obtain ⟨guard, frame, yes⟩ := visit.positive_body family entry states standard
    obtain ⟨positive, left, yesCode⟩ := tails (stop := .arm) (Nat.lt_of_le_of_lt forward visit.advances)
      frame.entered (states.forward (Nat.le_of_lt visit.advances)) (by change (tailOf (scan p) scope (positiveScan p scope state) .arm true).scan.position ≠ 0; rw [← visit.called]; exact visit.present)
    have yesInput : item.branch = body p scope (positiveScan p scope state) .arm true := visit.called
    rw [← yesInput, positiveScan_permission] at yesCode
    obtain ⟨advance, selected⟩ := exit_continued again
    let neg := negativeScan item
    have noEntry := frame.otherwise neg rfl yes.entry.started yes.entry.bounded
    have afterElsif : fixedAfter scope.text neg.scan.position "elsif" true ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt advance)
    obtain ⟨opened, progress⟩ := at_keyword noEntry "elsif" (by decide) afterElsif
    have reached := Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward
    have nextEntry : p.Entry scope next.value := by rw [selected]; exact opened
    have nextForward : state.value.scan.position ≤ next.value.scan.position := by
      rw [selected]; exact Nat.le_trans reached (Nat.le_of_lt progress)
    obtain ⟨rest, alternative, right, arms⟩ := ih closing (Nat.le_trans forward nextForward) nextEntry (states.forward nextForward)
    have nextFlag : next.value.allowProcedureCalls = state.value.allowProcedureCalls := by
      rw [selected]
      exact yes.flag.trans (positiveScan_permission p scope state)
    have falseFacts : next.value.scan.facts = item.whenFalse := by rw [selected]; rfl
    let remaining := Ordinary.withFacts after rest
    have no := arms.reading next.value remaining rfl rfl rfl rfl
    rw [nextFlag] at no
    have node : sourceArms p scope state = some (.conditional guard (sourceChild p scope (positiveScan p scope state) .arm)
        (.arms scope next)) := by
      simp only [sourceArms, visit.read_eq, frame.read entry.bounded, bind, Option.bind_some, again]
    refine ⟨_, _, SourceTree.Trace.conditional node left right, FlowDomain.join entry family (flow_domain yes.entry) arms.domain,
      arms.flag.trans nextFlag, arms.joined.trans (continue_join visit again rest), ?_⟩
    intro before out initial final initialMasks finalMasks
    have inputMasks : armEffects next.value = armEffects item.branch := by rw [selected]; rfl
    exact source_choice frame yesCode falseFacts inputMasks no rfl initial final initialMasks finalMasks

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
