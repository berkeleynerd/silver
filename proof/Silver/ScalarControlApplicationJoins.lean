module

public import Silver.ScalarControlApplicationGuardEntry
public import Silver.ApplicationPackageFlowJoins

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageEffects ApplicationPackageBodies ControlBlocks
open Ordinary (OriginalBody Scope)

structure FlowDomain {file} (p : OriginalBody file) (scope : Scope) (facts : ActiveFlow) : Prop where
  reader : ReaderDomain scope.ctx facts
  hidden : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction) → Hidden file.prefixBytes scope.ctx p.layout (scope.ctx.flow facts)

theorem flow_domain {file p scope scan} (entry : OriginalBody.Entry (file := file) p scope scan) :
    FlowDomain p scope scan.scan.facts :=
  ⟨⟨entry.compatible, entry.path⟩, fun role => (package_frame (caller_at entry) role).choose_spec.2.2.2⟩

theorem FlowDomain.join {file p scope scan a b} (entry : OriginalBody.Entry (file := file) p scope scan)
    (family : Family p scope) (one : FlowDomain p scope a) (two : FlowDomain p scope b) :
    FlowDomain p scope (a.join b) := by
  refine ⟨⟨joined_compatible entry.ready.scalars one.reader.cells two.reader.cells,
    PathFacts.Context.join_bounded one.reader.path two.reader.path⟩, ?_⟩
  intro role
  rw [ParseContext.flow_join]
  exact joined_hidden entry family.bounds role (one.hidden role) (two.hidden role)

def prefixJoin (state : Statement.Arms) (remaining : ActiveFlow) : ActiveFlow :=
  if state.haveYes then state.yes.join remaining else remaining

theorem finish_join {file p child scope state item} (visit : Visit (file := file) p child scope state item)
    (rest : ActiveFlow) : rest.join (accumulated item) = prefixJoin state (item.branch.scan.facts.join rest) := by
  rw [ActiveFlow.join_comm rest (accumulated item)]
  simp only [accumulated, visit.prior.1, visit.prior.2, prefixJoin]
  cases state.haveYes <;> simp only [Bool.false_eq_true, ite_false, ite_true, ActiveFlow.join_assoc]

theorem continue_join {file p child scope state item next} (visit : Visit (file := file) p child scope state item)
    (again : exitArm scope item = .continued next) (rest : ActiveFlow) :
    prefixJoin next rest = prefixJoin state (item.branch.scan.facts.join rest) := by
  obtain ⟨_, rfl⟩ := exit_continued again
  exact (ActiveFlow.join_comm ..).trans (finish_join visit rest)

theorem at_keyword {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (keyword : String) (word : keyword.toList ≠ [])
    (present : fixedAfter scope.text before.scan.position keyword true ≠ 0) :
    let after := atPosition before (fixedAfter scope.text before.scan.position keyword true)
    p.Entry scope after ∧ before.scan.position < after.scan.position := by
  rw [entry.text] at present ⊢
  obtain ⟨first, bound, forward⟩ := Guard.keyword_domain keyword word entry.started entry.bounded present
  exact ⟨at_position_entry entry _ first bound, forward⟩

/-- ELSE, ELSIF and END IF retain both package masks and the accumulated output flag. -/
def armEffects (scan : ApplicationScan) : Masks × Bool × DirectFields := (masks scan, branchEffects scan)

/-- ELSE starts at its token's successor. The omitted alternative starts
and ends at the restored false scan, carrying all prior arm effects. -/
theorem else_reading {file p child scope state} (tails : TailSound (file := file) p child scope)
    (entry : p.Entry scope state.value) (states : PriorStates scope state.value)
    (positive : (elseBranch child scope state).scan.position ≠ 0) :
    let out := elseBranch child scope state
    ∃ start, start.scan.facts = state.value.scan.facts ∧ armEffects start = armEffects state.value ∧
      TracedReading p scope state.value.allowProcedureCalls start out ∧
      p.Entry scope out ∧ out.allowProcedureCalls = state.value.allowProcedureCalls := by
  unfold elseBranch at positive ⊢
  dsimp only at positive ⊢
  split at positive
  · rename_i present
    rw [ite_eq_left present]
    obtain ⟨opened, advanced⟩ := at_keyword entry "else" (by decide) present
    have result := tails opened (states.forward (Nat.le_of_lt advanced)) positive
    exact ⟨atPosition state.value (fixedAfter scope.text state.value.scan.position "else" true),
      rfl, rfl, result.trace, result.entry, result.flag⟩
  · rename_i missing
    rw [ite_eq_right missing]
    exact ⟨_, rfl, rfl, TracedReading.empty .., entry, rfl⟩

theorem choice_reading {file p scope state item guard rest} (frame : GuardFrames (file := file) p scope state item guard)
    (yes : Success p scope (positiveScan p scope state) item.branch)
    {start finish : ApplicationScan} (negative : start.scan.facts = item.whenFalse)
    (otherMasks : armEffects start = armEffects item.branch)
    (no : TracedReading p scope state.value.allowProcedureCalls start finish) (last : finish.scan.facts = rest)
    {before after : ApplicationScan} (begins : state.value.scan.facts = before.scan.facts)
    (ends : after.scan.facts = item.branch.scan.facts.join rest)
    (initial : armEffects before = armEffects state.value) (final : armEffects after = armEffects finish) :
    TracedReading p scope state.value.allowProcedureCalls before after := by
  obtain ⟨positive, yesSource, yesTraits, yesTrace⟩ := yes.trace.decoded
  obtain ⟨alternative, noSource, noTraits, noTrace⟩ := no.decoded
  rw [← frame.positive] at yesSource
  rw [positiveScan_permission] at yesTraits
  have hazard : guard.thenInput.scan.outputOnInvalid = state.value.scan.outputOnInvalid := by
    rw [frame.source.input]
    rfl
  refine ⟨_, .conditional frame.source begins yesSource noSource (negative.trans frame.negative) ?_
      (.ofBranches hazard (congrArg Prod.snd initial).symm (congrArg Prod.snd otherMasks)
        (congrArg Prod.snd final)) .empty,
    p.choice_traits guard yesTraits noTraits, ?_⟩
  · rw [ends, ← last, ParseContext.flow_join]
  · have guarded : masks (positiveScan p scope state) = (masks before).guard scope.ctx scope.catalog guard := by
      calc
        _ = masks (Control.thenInput file.prefixBytes scope.ctx scope.catalog state.value guard.condition) :=
          congrArg masks (frame.positive.symm.trans frame.source.input)
        _ = (masks state.value).guard scope.ctx scope.catalog guard := by simp only [masks, Masks.guard, Control.thenInput, ApplicationScan.withReadEffect, ApplicationScan.readEffect, ScalarReadEffects.unionReads]
        _ = _ := congrArg (fun m : Masks => m.guard scope.ctx scope.catalog guard) (congrArg Prod.fst initial).symm
    rw [guarded] at yesTrace
    rw [show masks start = masks item.branch from congrArg Prod.fst otherMasks] at noTrace
    rw [show masks after = masks finish from congrArg Prod.fst final]
    exact .conditional ⟨_, _, frame.parsed⟩ yesTrace noTrace .empty

/-- Only the suffix of the original Ada arm accumulator becomes the
false subtree of an enclosing elsif. The caller adds its completed true arms. -/
structure DecodedArms {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms)
    (after : ApplicationScan) (suffix : ActiveFlow) : Prop where
  domain : FlowDomain p scope suffix
  flag : after.allowProcedureCalls = state.value.allowProcedureCalls
  joined : after.scan.facts = prefixJoin state suffix
  reading : ∀ before out : ApplicationScan, state.value.scan.facts = before.scan.facts → out.scan.facts = suffix →
    armEffects before = armEffects state.value → armEffects out = armEffects after → TracedReading p scope state.value.allowProcedureCalls before out

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
