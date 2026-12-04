module

public import Silver.ScalarControlApplicationJoins

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageBodies
open Ordinary (OriginalBody Scope)

theorem ArmWalk.decoded {file p child scope state finish} (walk : ArmWalk (file := file) p child scope state finish)
    (family : Family p scope) (tails : TailSound p child scope) (outer : ApplicationScan) :
    ∀ {after}, Ending child scope outer finish after → p.Entry scope state.value → PriorStates scope state.value →
      ∃ suffix, DecodedArms p scope state after suffix := by
  induction walk with
  | @stop state item finish visit stopped =>
    intro after closing entry states
    obtain ⟨guard, frame, yes⟩ := visit.positive_body family entry states tails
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
    let other := elseBranch child scope finish
    obtain ⟨start, equal, noMasks, no, returned, flag⟩ := else_reading tails noEntry noStates closing.branch
    have noRead : TracedReading p scope state.value.allowProcedureCalls start other := permission ▸ no
    have afterFlow : after.scan.facts = other.scan.facts.join (accumulated item) := by
      rw [closing.closing]
      change other.scan.facts.join finish.yes = _
      rw [congrArg Statement.Arms.yes last]
    have permitted : after.allowProcedureCalls = other.allowProcedureCalls := by rw [closing.closing]; rfl
    refine ⟨item.branch.scan.facts.join other.scan.facts, FlowDomain.join entry family (flow_domain yes.entry)
      (flow_domain returned), permitted.trans (flag.trans permission), afterFlow.trans (finish_join visit _), ?_⟩
    intro before out initial final initialMasks finalMasks
    have inputMasks : armEffects start = armEffects item.branch := noMasks.trans (by rw [restored]; rfl)
    have resultMasks : armEffects after = armEffects other := by rw [closing.closing]; rfl
    exact choice_reading frame yes (equal.trans negative) inputMasks noRead rfl initial final initialMasks (finalMasks.trans resultMasks)
  | @more state item next finish visit again _ ih =>
    intro after closing entry states
    obtain ⟨guard, frame, yes⟩ := visit.positive_body family entry states tails
    obtain ⟨advance, selected⟩ := exit_continued again
    let neg := negativeScan item
    have noEntry := frame.otherwise neg rfl yes.entry.started yes.entry.bounded
    have afterElsif : fixedAfter scope.text neg.scan.position "elsif" true ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt advance)
    obtain ⟨opened, progress⟩ := at_keyword noEntry "elsif" (by decide) afterElsif
    have reached := Nat.le_trans (Nat.le_of_lt visit.advances) yes.forward
    have nextEntry : p.Entry scope next.value := by rw [selected]; exact opened
    have nextStates : PriorStates scope next.value := by
      rw [selected]
      exact states.forward (Nat.le_trans reached (Nat.le_of_lt progress))
    obtain ⟨rest, arms⟩ := ih closing nextEntry nextStates
    have nextFlag : next.value.allowProcedureCalls = state.value.allowProcedureCalls := by
      rw [selected]
      exact yes.flag.trans (positiveScan_permission p scope state)
    have falseFacts : next.value.scan.facts = item.whenFalse := by rw [selected]; rfl
    let remaining := Ordinary.withFacts after rest
    have no := arms.reading next.value remaining rfl rfl rfl rfl
    rw [nextFlag] at no
    refine ⟨item.branch.scan.facts.join rest, FlowDomain.join entry family (flow_domain yes.entry) arms.domain,
      arms.flag.trans nextFlag, arms.joined.trans (continue_join visit again rest), ?_⟩
    intro before out initial final initialMasks finalMasks
    have inputMasks : armEffects next.value = armEffects item.branch := by rw [selected]; rfl
    exact choice_reading frame yes falseFacts inputMasks no rfl initial final initialMasks finalMasks

/-- All of the clauses are real physical visits. The initial empty
accumulator and the semicolon close give the same flow as the nested choices. -/
theorem conditional_result {file p child scope before} (family : Family (file := file) p scope)
    (tails : TailSound p child scope) (entry : p.Entry scope before) (states : PriorStates scope before)
    (opening : Keyword.conditional.after scope before ≠ 0)
    (accepted : (conditional p child scope before).scan.position ≠ 0) :
    Success p scope before (conditional p child scope before) ∧
      before.scan.position < (conditional p child scope before).scan.position := by
  let first := firstArm scope before
  let output := conditional p child scope before
  obtain ⟨finish, visits, closing⟩ := conditional_source accepted
  obtain ⟨opened, progress⟩ := at_keyword entry "if" (by decide) opening
  have accepts : p.Entry scope first.value := opened
  obtain ⟨suffix, result⟩ := visits.decoded family tails before closing accepts (states.forward (Nat.le_of_lt progress))
  have returned : output.scan.facts = suffix := result.joined
  have limit : output.scan.position ≤ file.prefixBytes.length + 1 := by
    rw [show output = conditional p child scope before from rfl, closing.closing, ← entry.text]
    exact fixedAfter_result_bound _ _ ";" false (by decide)
  have outFacts : FlowDomain p scope output.scan.facts := returned ▸ result.domain
  exact ⟨⟨result.reading before output rfl returned rfl rfl, entry_with_facts entry output
    (Nat.le_trans entry.started (Nat.le_of_lt closing.advanced)) limit outFacts.reader outFacts.hidden,
    result.flag, Nat.le_of_lt closing.advanced⟩, closing.advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
