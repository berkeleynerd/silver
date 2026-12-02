module

public import Silver.ScalarControlApplicationStatementEquation
public import Silver.ScalarControlSourceTrace
public import Silver.ScalarControlLoopReading
public import Silver.ScalarControlSourceLeaf

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose ApplicationPackages ApplicationPackageBodies ControlBlocks
open Ordinary (OriginalBody Scope)
open SourceTree (Node)

inductive SourceSite
  | range (scope : Scope) (before : ApplicationScan) (endAt : Nat)
  | statement (scope : Scope) (before : ApplicationScan)
  | arms (scope : Scope) (state : Statement.Arms)
  | alternative (scope : Scope) (state : Statement.Arms)

noncomputable def sourceRange {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) (endAt : Nat) :
    Option (Node SourceSite) :=
  if before.scan.position = endAt then some (.leaf .empty) else
    let next := scan p ⟨.statement, scope, before⟩
    if before.scan.position < next.scan.position ∧ next.scan.position ≤ endAt then
      some (.sequence (.statement scope before) (.range scope next endAt))
    else none

noncomputable def sourceChild {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan)
    (stop : BodyStop) : SourceSite :=
  .range scope before (body p scope before stop true).scan.position

noncomputable def sourceStatement {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) :
    Option (Node SourceSite) :=
  match select scope before with
  | .invalid => none
  | .basic => (p.site scope before).block.map Node.leaf
  | .loop => do
    let s := p.loopSite scope before
    let r ← Loop.read .application s
    let h ← s.header
    let inner := p.innerScope scope before r
    let child := body p inner (s.enter r) .endOnly true
    let endScan := Loop.ending s r child
    if child.scan.position = 0 ∨ endScan.scan.position ≤ before.scan.position ∨ !validBody scope.text scope.ctx endScan.scan then none
    else some (.iteration (s.inner r) (s.ctx.scalarNames.length + 1) h (sourceChild p inner (s.enter r) .endOnly))
  | .conditional => do
    let first := firstArm scope before
    let child := tailOf (scan p)
    let result ← Statement.armsFuel (armStep p child scope) (scope.text.length + 1 - first.value.scan.position + 1) first
    let finished ← result
    if (closeIf child scope before finished).scan.position = 0 then none else some (.follow (.arms scope first))

noncomputable def sourceArms {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms) :
    Option (Node SourceSite) := do
  let child := tailOf (scan p)
  let item ← readArm p child scope state
  let guard ← Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
    (p.sources.lengths [] scope.ctx) state.value
  let positive := sourceChild p scope (positiveScan p scope state) .arm
  match exitArm scope item with
  | .failed => none
  | .finished last => some (.conditional guard positive (.alternative scope last))
  | .continued next => some (.conditional guard positive (.arms scope next))

noncomputable def sourceAlternative {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms) :
    Option (Node SourceSite) :=
  let next := fixedAfter scope.text state.value.scan.position "else" true
  if next = 0 then some (.leaf .empty) else
    some (.follow (sourceChild p scope (atPosition state.value next) .endOnly))

/-- The range has a fixed physical endpoint. Statement dispatch, original
callee rows, condition/THEN, ELSE/ELSIF, closed IF, loop opening and END LOOP
are all chosen by the corresponding source calls. -/
noncomputable def sourceStep {file} (p : OriginalBody file) : SourceSite → Option (Node SourceSite)
  | .range scope before endAt => sourceRange p scope before endAt
  | .statement scope before => sourceStatement p scope before
  | .arms scope state => sourceArms p scope state
  | .alternative scope state => sourceAlternative p scope state

abbrev SourceTrace {file} (p : OriginalBody file) (scope : Scope) (before after : ApplicationScan) (code : Block) : Prop :=
  SourceTree.Trace (sourceStep p) (.range scope before after.scan.position) code

theorem SourceTrace.unique {file p scope before after a b}
    (one : SourceTrace (file := file) p scope before after a) (two : SourceTrace p scope before after b) :
    a = b := SourceTree.Trace.unique one two

theorem SourceTrace.empty {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) :
    SourceTrace p scope before before .empty :=
  SourceTree.Trace.leaf (by change sourceRange p scope before before.scan.position = _; simp [sourceRange])

theorem SourceTrace.prepend {file} {p : OriginalBody file} {scope before next finish one rest}
    (head : SourceTree.Trace (sourceStep p) (.statement scope before) one)
    (found : scan p ⟨.statement, scope, before⟩ = next) (advanced : before.scan.position < next.scan.position)
    (forward : next.scan.position ≤ finish.scan.position)
    (tail : SourceTrace p scope next finish rest) : SourceTrace p scope before finish (one.append rest) := by
  apply SourceTree.Trace.sequence _ head tail
  change sourceRange p scope before finish.scan.position = _
  have moved := Nat.ne_of_lt (Nat.lt_of_lt_of_le advanced forward)
  simp only [sourceRange, ite_eq_right moved, found, ite_eq_left (And.intro advanced forward)]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
