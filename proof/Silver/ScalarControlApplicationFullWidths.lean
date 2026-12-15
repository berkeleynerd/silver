module

public import Silver.ProtectedApplicationBasicWidths
public import Silver.ScalarControlApplicationFullScan

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageBodies ScalarReadEffects
open ProtectedObjects.Completion (ScanWidth)
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

private theorem guard_width (text : Source) (before : ApplicationScan) (raw : Guard.Result)
    (width : ScanWidth before) : ScanWidth (Guard.branch text before raw) := by
  simpa only [ScanWidth, Guard.branch] using union_scan_width before raw.2 width

private def ArmWidth : Statement.ArmStep → Prop
  | .failed => True
  | .finished next | .continued next => ScanWidth next.value

private theorem read_arm_width {file p child scope before after}
    (tails : ∀ scope before stop required, ScanWidth before → ScanWidth (child scope before stop required))
    (width : ScanWidth before.value) (read : readArm (file := file) p child scope before = some after) :
    ScanWidth after.branch := by
  have enteredWidth := guard_width scope.text before.value (p.condition scope before.value.scan.position before.value.scan.facts) width
  unfold readArm at read
  dsimp only at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · split at read
      · contradiction
      · cases read
        exact tails _ _ _ _ enteredWidth

private theorem exit_arm_width (scope : Scope) (read : Statement.ReadArm) (width : ScanWidth read.branch) :
    ArmWidth (exitArm scope read) := by
  unfold exitArm
  dsimp only
  split
  · exact width
  · split
    · trivial
    · exact width

private theorem arm_width {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (before : Statement.Arms)
    (tails : ∀ scope before stop required, ScanWidth before → ScanWidth (child scope before stop required))
    (width : ScanWidth before.value) : ArmWidth (armStep p child scope before) := by
  unfold armStep
  cases read : readArm p child scope before with
  | none => trivial
  | some after => exact exit_arm_width scope after (read_arm_width tails width read)

private theorem arms_width (step : Statement.Arms → Statement.ArmStep)
    (each : ∀ before, ScanWidth before.value → ArmWidth (step before))
    (fuel : Nat) (before after : Statement.Arms) (width : ScanWidth before.value)
    (ran : Statement.armsFuel step fuel before = some (some after)) : ScanWidth after.value := by
  induction fuel generalizing before with
  | zero => contradiction
  | succ fuel ih =>
    have next := each before width
    unfold Statement.armsFuel at ran
    cases selected : step before with
    | failed => simp only [selected, Option.some.injEq, reduceCtorEq] at ran
    | finished result => rw [selected] at ran next; cases ran; exact next
    | continued result => rw [selected] at ran next; exact ih result next ran

private theorem else_width (child : Tail) (scope : Scope) (state : Statement.Arms)
    (tails : ∀ scope before stop required, ScanWidth before → ScanWidth (child scope before stop required))
    (width : ScanWidth state.value) : ScanWidth (elseBranch child scope state) := by
  unfold elseBranch
  dsimp only
  split
  · exact tails _ _ _ _ width
  · exact width

private theorem close_width (child : Tail) (scope : Scope) (before : ApplicationScan) (state : Statement.Arms)
    (tails : ∀ scope before stop required, ScanWidth before → ScanWidth (child scope before stop required))
    (width : ScanWidth state.value) : ScanWidth (closeIf child scope before state) := by
  unfold closeIf
  dsimp only
  split
  · exact invalid_scan_width _
  · unfold validate
    split
    · exact invalid_scan_width _
    · exact else_width _ _ _ tails width

theorem full_conditional_width {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (before : ApplicationScan)
    (tails : ∀ scope before stop required, ScanWidth before → ScanWidth (child scope before stop required))
    (width : ScanWidth before) : ScanWidth (conditional p child scope before) := by
  unfold conditional
  dsimp only
  split
  · rename_i after ran
    exact close_width _ _ _ _ tails (arms_width _ (fun state => arm_width p child scope state tails) _ _ _ width ran)
  · exact invalid_scan_width _

attribute [local irreducible] Loop.Site.allowed loopIsArray loopArrayAllowed loopRange
  Loop.Site.arrayResult Loop.Site.rangeResult Loop.Site.countedResult Loop.Site.pair

private theorem loop_input_width {file} (scanner : Loop.Scanner) (site : Loop.Site file) {result : Loop.Result}
    (width : ScanWidth site.before) (read : Loop.read scanner site = some result) : ScanWidth result.input := by
  have arrayWidth : ScanWidth site.arrayResult.input := by
    simpa only [ScanWidth, Loop.Site.arrayResult, Loop.Site.positioned] using width
  have rangeWidth : ScanWidth site.rangeResult.input := by
    simpa only [ScanWidth, Loop.Site.rangeResult, Loop.Site.positioned] using width
  have countedWidth : ScanWidth site.countedResult.input := by
    exact ⟨by simp only [Loop.Site.countedResult, Counted.Bounds.input, ApplicationScan.withReadEffect,
        unionReads, stateUnion, List.length_map, List.length_range],
      by simpa only [Loop.Site.countedResult, Counted.Bounds.input, ApplicationScan.withReadEffect] using width.2.1,
      by simp only [Loop.Site.countedResult, Counted.Bounds.input, ApplicationScan.withReadEffect,
        unionReads, unionCallees, List.length_map, List.length_range]⟩
  have finished (next : Loop.Result) (native : ScanWidth next.input)
      (parsed : Loop.finish site.before next = some result) : ScanWidth result.input := by
    unfold Loop.finish at parsed
    split at parsed
    · cases parsed; exact native
    · contradiction
  unfold Loop.read at read
  split at read
  · contradiction
  · split at read
    · split at read
      · exact finished site.arrayResult arrayWidth read
      · contradiction
    · split at read
      · exact finished site.rangeResult rangeWidth read
      · exact finished site.countedResult countedWidth read

theorem full_loop_width {file} (site : Loop.Site file) (child : Tail) (scope : Scope)
    (tails : ∀ scope before stop required, ScanWidth before → ScanWidth (child scope before stop required))
    (width : ScanWidth site.before) : ScanWidth (Loop.statement .application site (loopCalls child scope)) := by
  unfold Loop.statement
  cases read : Loop.read .application site with
  | none => exact invalid_scan_width _
  | some result =>
    dsimp only
    split
    · exact invalid_scan_width _
    · split
      · exact invalid_scan_width _
      · exact tails _ _ _ _ (loop_input_width _ _ width read)

theorem full_statement_width {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (before : ApplicationScan)
    (tails : ∀ scope before stop required, ScanWidth before → ScanWidth (child scope before stop required))
    (width : ScanWidth before) : ScanWidth (fullStatement p child scope before) := by
  unfold fullStatement
  cases select scope before with
  | invalid => exact invalid_scan_width _
  | conditional => exact full_conditional_width _ _ _ _ tails width
  | loop => exact full_loop_width _ _ _ tails width
  | basic => exact ProtectedObjects.ApplicationBasic.read_width _ width

theorem full_tail_width (step : Reader) (scope : Scope) (before : ApplicationScan) (stop : BodyStop) (required : Bool)
    (steps : ∀ scope before, ScanWidth before → ScanWidth (step scope before))
    (width : ScanWidth before) : ScanWidth (tail step scope before stop required) := by
  by_cases zero : ((tailFrame scope).run (reader step) before stop required).scan.position = 0
  · simp only [tail, zero, ↓reduceIte]
    exact ⟨List.length_replicate, List.length_replicate, List.length_replicate⟩
  · have equation : tail step scope before stop required = (tailFrame scope).run (reader step) before stop required :=
      ite_eq_right zero
    rw [equation]
    obtain ⟨⟨_, reading, _⟩, _⟩ := (tailFrame scope).original (reader step) before stop required rfl zero
    apply ApplicationTail.reading_preserves reading width
    intro prior after priorWidth _ _ read _
    rw [← read]
    exact steps _ _ priorWidth

/-- Table widths hold on the complete recursive interpretation, including
rejected children, all branch arms and every loop-entry and loop-exit path. -/
theorem fullScan_width {file} (p : OriginalBody file) (site : Invocation) (width : ScanWidth site.before) :
    ScanWidth (fullScan p site) := by
  rw [fullScan_eq]
  have children (child : Invocation) (prior : ScanWidth child.before) :
      ScanWidth (below file site (fullScan p) child) := by
    by_cases smaller : child.weight file < site.weight file
    · rw [show below file site (fullScan p) child = fullScan p child from ite_eq_left smaller]
      exact fullScan_width p child prior
    · rw [show below file site (fullScan p) child = Basic.invalid child.before from ite_eq_right smaller]
      exact invalid_scan_width _
  cases site with
  | mk routine scope before =>
    cases routine with
    | statement => exact full_statement_width _ _ _ _ (fun scope before stop required prior =>
        children ⟨.tail stop required, scope, before⟩ prior) width
    | tail stop required => exact full_tail_width _ _ _ _ _ (fun scope before prior =>
        children ⟨.statement, scope, before⟩ prior) width
termination_by site.weight file

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
