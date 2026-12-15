module

public import Silver.ProtectedApplicationBasicSource
public import Silver.ScalarControlApplicationFullScan
public import Silver.ScalarControlApplicationSourceTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageBodies ControlBlocks
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)
open SourceTree (Node)

noncomputable def fullSourceRange {file} (p : OriginalBody file) (scope : Scope)
    (before : ApplicationScan) (endAt : Nat) : Option (Node SourceSite) :=
  if before.scan.position = endAt then some (.leaf .empty) else
    let next := fullScan p ⟨.statement, scope, before⟩
    if before.scan.position < next.scan.position ∧ next.scan.position ≤ endAt then
      some (.sequence (.statement scope before) (.range scope next endAt))
    else none

noncomputable def fullSourceChild {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan)
    (stop : BodyStop) : SourceSite :=
  .range scope before (fullBody p scope before stop true).scan.position

noncomputable def fullSourceStatement {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) :
    Option (Node SourceSite) :=
  match select scope before with
  | .invalid => none
  | .basic => (ProtectedObjects.ApplicationBasic.block (p.site scope before)).map Node.leaf
  | .loop => do
    let s := p.loopSite scope before
    let r ← Loop.read .application s
    let h ← s.header
    let inner := p.innerScope scope before r
    let child := fullBody p inner (s.enter r) .endOnly true
    let endScan := Loop.ending s r child
    if child.scan.position = 0 ∨ endScan.scan.position ≤ before.scan.position ∨ !validBody scope.text scope.ctx endScan.scan then none
    else some (.iteration (s.inner r) (s.ctx.scalarNames.length + 1) h (fullSourceChild p inner (s.enter r) .endOnly))
  | .conditional => do
    let first := firstArm scope before
    let child := tailOf (fullScan p)
    let result ← Statement.armsFuel (armStep p child scope) (scope.text.length + 1 - first.value.scan.position + 1) first
    let finished ← result
    if (closeIf child scope before finished).scan.position = 0 then none else some (.follow (.arms scope first))

noncomputable def fullSourceArms {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms) :
    Option (Node SourceSite) := do
  let child := tailOf (fullScan p)
  let item ← readArm p child scope state
  let guard ← Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
    (p.sources.lengths [] scope.ctx) state.value
  let positive := fullSourceChild p scope (positiveScan p scope state) .arm
  match exitArm scope item with
  | .failed => none
  | .finished last => some (.conditional guard positive (.alternative scope last))
  | .continued next => some (.conditional guard positive (.arms scope next))

noncomputable def fullSourceAlternative {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms) :
    Option (Node SourceSite) :=
  let next := fixedAfter scope.text state.value.scan.position "else" true
  if next = 0 then some (.leaf .empty) else
    some (.follow (fullSourceChild p scope (atPosition state.value next) .endOnly))

/-- The complete application source tree follows the same physical control
sites and strict scanner rank as fullScan. Basic leaves use the complete
Application_Basic decoder, and every control child uses fullBody/fullScan. -/
noncomputable def fullSourceStep {file} (p : OriginalBody file) : SourceSite → Option (Node SourceSite)
  | .range scope before endAt => fullSourceRange p scope before endAt
  | .statement scope before => fullSourceStatement p scope before
  | .arms scope state => fullSourceArms p scope state
  | .alternative scope state => fullSourceAlternative p scope state

abbrev FullSourceTrace {file} (p : OriginalBody file) (scope : Scope)
    (before after : ApplicationScan) (code : Block) : Prop :=
  SourceTree.Trace (fullSourceStep p) (.range scope before after.scan.position) code

theorem fullSourceStep_layout {file} (p : OriginalBody file) (frame : FrameLayout) :
    fullSourceStep (p.withLayout frame) = fullSourceStep p := by
  have scans : fullScan (p.withLayout frame) = fullScan p := funext (fullScan_layout p frame)
  funext site
  cases site <;> simp only [fullSourceStep, fullSourceRange, fullSourceArms, fullSourceStatement,
    fullSourceAlternative, fullSourceChild, fullBody, scans] <;> rfl

theorem FullSourceTrace.layout {file} (p : OriginalBody file) (frame : FrameLayout) {scope before after code} :
    FullSourceTrace (p.withLayout frame) scope before after code ↔ FullSourceTrace p scope before after code := by
  simp only [FullSourceTrace, fullSourceStep_layout]

theorem FullSourceTrace.unique {file p scope before after a b}
    (one : FullSourceTrace (file := file) p scope before after a) (two : FullSourceTrace p scope before after b) :
    a = b := SourceTree.Trace.unique one two

theorem FullSourceTrace.empty {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) :
    FullSourceTrace p scope before before .empty :=
  SourceTree.Trace.leaf (by change fullSourceRange p scope before before.scan.position = _; simp [fullSourceRange])

theorem FullSourceTrace.prepend {file} {p : OriginalBody file} {scope before next finish one rest}
    (head : SourceTree.Trace (fullSourceStep p) (.statement scope before) one)
    (found : fullScan p ⟨.statement, scope, before⟩ = next) (advanced : before.scan.position < next.scan.position)
    (forward : next.scan.position ≤ finish.scan.position)
    (tail : FullSourceTrace p scope next finish rest) : FullSourceTrace p scope before finish (one.append rest) := by
  apply SourceTree.Trace.sequence _ head tail
  change fullSourceRange p scope before finish.scan.position = _
  have moved := Nat.ne_of_lt (Nat.lt_of_lt_of_le advanced forward)
  simp only [fullSourceRange, ite_eq_right moved, found, ite_eq_left (And.intro advanced forward)]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
