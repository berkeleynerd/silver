module

public import Silver.ScalarControlPackageLoop
public import Silver.ScalarApplicationTailComposition
public import Silver.ApplicationPackageBodiesStatementProgress

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose PackageBindings ApplicationPackages ApplicationPackageBodies
open Ordinary (OriginalBody Scope)

abbrev Tail := Scope → ApplicationScan → BodyStop → Bool → ApplicationScan
abbrev Reader := Scope → ApplicationScan → ApplicationScan

inductive ChildSite | arm | alternative | loop

def ChildSite.stop : ChildSite → BodyStop
  | .arm => .arm
  | .alternative | .loop => .endOnly

def ChildSite.run (site : ChildSite) (child : Tail) (scope : Scope) (input : ApplicationScan) :=
  child scope input site.stop true

def validCell (ctx : ParseContext) (facts : ActiveFlow) (offset : Nat) : Bool :=
  let slot := offset + 1
  let row := ScalarExpression.binding ctx.scalarNames slot
  let value := facts.values.getD offset .empty
  if row.mutable then !value.isEmpty && value.included row.declaredBounds
  else if ctx.declarationCount < slot then value.included row.bounds
  else if row.bounds.lower < row.bounds.upper then !value.isEmpty && value.included row.bounds
  else decide (value = row.bounds)

def validBody (text : Source) (ctx : ParseContext) (scan : BodyScan) : Bool :=
  decide (scan.position ≤ text.length + 1 ∧ scan.target ≤ ctx.names.length ∧
    scan.facts.count = ctx.scalarNames.length) && (List.range scan.facts.count).all (validCell ctx scan.facts)

def atPosition (value : ApplicationScan) (position : Nat) : ApplicationScan :=
  {value with scan := {value.scan with position}}

def tailFrame (scope : Scope) : ApplicationTail.Frame := ⟨scope.text, scope.ctx, scope.catalog, scope.procedures⟩

def reader (step : Reader) : ApplicationTail.Reader :=
  fun text ctx input catalog procedures => step ⟨text, ctx, catalog, procedures⟩ input

/-- The two masks physically belong to Body_Scan. Invalid_Application calls
Invalid_Body on the returned scan, which clears both masks and retains the
application-level caller permission. -/
def tail (step : Reader) (scope : Scope) (input : ApplicationScan) (stop : BodyStop) (required : Bool) : ApplicationScan :=
  let result := (tailFrame scope).run (reader step) input stop required
  if result.scan.position = 0 then
    {result with
      reads := emptyStateSet
      watchedObject := false
      queriesValidity := false
      directCallees := emptyRoutineSet
      writes := emptyStateSet}
  else result

theorem tail_success {step scope input stop required} (accepted : (tail step scope input stop required).scan.position ≠ 0) :
    tail step scope input stop required = (tailFrame scope).run (reader step) input stop required := by
  by_cases zero : ((tailFrame scope).run (reader step) input stop required).scan.position = 0
  · exact False.elim (accepted (by simp only [tail, zero, ite_true]))
  · simp only [tail, zero, ite_false]

noncomputable def basic {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) : ApplicationScan :=
  let raw := (p.site scope before).read
  {raw with allowProcedureCalls := before.allowProcedureCalls}

theorem basic_wrapper {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) :
    basic p scope before = Basic.ApplicationAction.basic.run
      (fun _ _ input catalog procedures flag =>
        (p.site {scope with catalog, procedures} {input with allowProcedureCalls := flag}).read)
      scope.text scope.ctx before scope.catalog scope.procedures := rfl

noncomputable def readArm {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (state : Statement.Arms) :
    Option Statement.ReadArm :=
  let start := state.value.scan.position
  let raw := p.condition scope start state.value.scan.facts
  if raw.1.after = 0 then none else
    let entered := Guard.branch scope.text state.value raw
    if entered.scan.position ≤ start then none else
      let branch := ChildSite.arm.run child scope entered
      if branch.scan.position = 0 then none else some ⟨branch, state.yes, state.haveYes, raw.1.whenFalse, start⟩

def exitArm (scope : Scope) (read : Statement.ReadArm) : Statement.ArmStep :=
  let yes := if read.haveYes then read.yes.join read.branch.scan.facts else read.branch.scan.facts
  let value := Ordinary.withFacts read.branch read.whenFalse
  let following := fixedAfter scope.text value.scan.position "elsif" true
  if following = 0 then .finished ⟨value, yes, true⟩
  else if following ≤ read.start then .failed else .continued ⟨atPosition value following, yes, true⟩

noncomputable def armStep {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (state : Statement.Arms) :
    Statement.ArmStep :=
  match readArm p child scope state with
  | none => .failed
  | some read => exitArm scope read

def validate (scope : Scope) (before result : ApplicationScan) : ApplicationScan :=
  if result.scan.position ≤ before.scan.position ∨ !validBody scope.text scope.ctx result.scan
  then Basic.invalid before else result

def elseBranch (child : Tail) (scope : Scope) (state : Statement.Arms) : ApplicationScan :=
  let found := fixedAfter scope.text state.value.scan.position "else" true
  if found ≠ 0 then ChildSite.alternative.run child scope (atPosition state.value found) else state.value

def closeIf (child : Tail) (scope : Scope) (before : ApplicationScan) (state : Statement.Arms) : ApplicationScan :=
  let branch := elseBranch child scope state
  if branch.scan.position = 0 then Basic.invalid before else
    validate scope before (Ordinary.close scope.text (Ordinary.withFacts branch (branch.scan.facts.join state.yes)) "if")

def firstArm (scope : Scope) (before : ApplicationScan) : Statement.Arms :=
  ⟨atPosition before (fixedAfter scope.text before.scan.position "if" true), before.scan.facts, false⟩

noncomputable def conditional {file} (p : OriginalBody file) (child : Tail) (scope : Scope)
    (before : ApplicationScan) : ApplicationScan :=
  let first := firstArm scope before
  match Statement.armsFuel (armStep p child scope) (scope.text.length + 1 - first.value.scan.position + 1) first with
  | some (some finished) => closeIf child scope before finished
  | _ => Basic.invalid before

def loopCalls (child : Tail) (scope : Scope) : Loop.ChildCalls .application :=
  .application (fun ctx => child {scope with ctx}) (validBody scope.text)

theorem loop_child {file} (child : Tail) (scope : Scope) (site : Loop.Site file) (r : Loop.Result) :
    (loopCalls child scope).run site r = ChildSite.loop.run child {scope with ctx := site.inner r} (site.enter r) := rfl

inductive Branch | invalid | conditional | loop | basic
inductive Keyword | conditional | loop

def Keyword.word : Keyword → String | .conditional => "if" | .loop => "for"

def Keyword.after (keyword : Keyword) (scope : Scope) (input : ApplicationScan) :=
  fixedAfter scope.text input.scan.position keyword.word true

def select (scope : Scope) (input : ApplicationScan) : Branch :=
  if input.scan.position = 0 then .invalid
  else if Keyword.conditional.after scope input ≠ 0 then .conditional
  else if Keyword.loop.after scope input ≠ 0 then
    if scope.catalog.role = .protectedAction then .invalid else .loop
  else .basic

theorem selected_loop_ordinary {scope : Scope} {input : ApplicationScan}
    (selected : select scope input = .loop) : scope.catalog.role ≠ .protectedAction := by
  intro action
  simp only [select, action, ↓reduceIte] at selected
  repeat' (split at selected)
  all_goals contradiction

theorem selected_conditional_open {scope : Scope} {input : ApplicationScan}
    (selected : select scope input = .conditional) : Keyword.conditional.after scope input ≠ 0 := by
  intro absent
  simp only [select, absent, ne_eq, not_true_eq_false, ite_false] at selected
  repeat' (split at selected)
  all_goals contradiction

noncomputable def Branch.run {file} (branch : Branch) (p : OriginalBody file)
    (child : Tail) (scope : Scope) (input : ApplicationScan) : ApplicationScan :=
  match branch with
  | .invalid => Basic.invalid input
  | .conditional => Application.conditional p child scope input
  | .loop => Loop.statement .application (p.loopSite scope input) (loopCalls child scope)
  | .basic => Application.basic p scope input

noncomputable def statement {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (input : ApplicationScan) :=
  (select scope input).run p child scope input

/-- Lexical recursion passes the same complete catalogue and procedure table
to every nested tail, with the extended context only inside a loop. -/
noncomputable def execute {file} (p : OriginalBody file) : Nat → Reader
  | 0 => fun _ before => Basic.invalid before
  | n + 1 => statement p (tail (execute p n))

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
