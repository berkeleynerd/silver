module

public import Silver.PredicateBodyExpressions
public import Silver.ScalarCallControlCondition
public import Silver.ScalarOutputBasicDispatch

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative Compose ApplicationPackages PackageBindings

structure Scope where
  text : Source
  ctx : ParseContext
  catalog : Visibility.Catalog
  procedures : ProcedureBindings.Metadata

structure Calls where
  condition : Scope → Nat → ActiveFlow → ConditionResult × ScalarReadEffects.ReadEffect
  basic : Scope → ApplicationScan → ApplicationScan
  statement : Scope → ApplicationScan → ApplicationScan
  loopBody : Scope → ApplicationScan → ApplicationScan
  conditional : Scope → ApplicationScan → ApplicationScan
  alternative : Scope → ApplicationScan → ApplicationScan
  tailModel : Scope → ApplicationScan → BodyStop → ApplicationScan
  tail : Scope → ApplicationScan → BodyStop → ApplicationScan
  read : Scope → ApplicationScan → BodyStop → ApplicationScan

structure Frame where
  scope : Scope
  before : ApplicationScan
  result : ApplicationScan := Basic.invalid before
  cond : ConditionResult := invalidCondition before.scan.facts
  yes : ActiveFlow := before.scan.facts.invalid
  stop : BodyStop := .endOnly

def withFacts (value : ApplicationScan) (facts : ActiveFlow) : ApplicationScan :=
  {value with scan := {value.scan with facts}}

def token (t : Source) (value : ApplicationScan) (kind : ShellToken) : ApplicationScan :=
  {value with scan := bodyToken t value.scan kind}

def stopAt (s : Frame) : StopRef → BodyStop
  | .literal stop => stop
  | .current => s.stop

/-- The ordinary Ada scanner carries its two masks in Body_Scan. ApplicationScan
is the shared Lean representation of those masks and the ordinary scan. -/
def value (calls : Calls) (s : Frame) : ScanExpr → ApplicationScan
  | .input => s.before
  | .result => s.result
  | .invalid e | .invalidModel e => Basic.invalid (value calls s e)
  | .token kind e => token s.scope.text (value calls s e) kind
  | .basic e => calls.basic s.scope (value calls s e)
  | .statement e => calls.statement s.scope (value calls s e)
  | .loop e => calls.loopBody s.scope (value calls s e)
  | .conditional e => calls.conditional s.scope (value calls s e)
  | .alternative e => calls.alternative s.scope (value calls s e)
  | .tailModel stop e => calls.tailModel s.scope (value calls s e) (stopAt s stop)
  | .tail stop e => calls.tail s.scope (value calls s e) (stopAt s stop)
  | .read stop e => calls.read s.scope (value calls s e) (stopAt s stop)

def facts (s : Frame) : FactsExpr → ActiveFlow
  | .result => s.result.scan.facts
  | .yes => s.yes
  | .whenTrue => s.cond.whenTrue
  | .whenFalse => s.cond.whenFalse

def test (calls : Calls) (s : Frame) : Test → Bool
  | .zero e => decide ((value calls s e).scan.position = 0)
  | .nonadvancing e => decide ((value calls s e).scan.position ≤ s.before.scan.position)
  | .present tok e => decide (tokenAfter s.scope.text (value calls s e).scan.position tok ≠ 0)
  | .stop e => atBodyStop s.scope.text (value calls s e).scan.position s.stop

def model (calls : Calls) (s : Frame) : ModelExpr → ApplicationScan
  | .value e => value calls s e
  | .group e => model calls s e
  | .choose t yes no | .elsif t yes no => if test calls s t then model calls s yes else model calls s no
  | .localResult e body => model calls {s with result := value calls s e} body

def dispatch : ModelExpr :=
  .choose (.zero .input) (.value (.invalid .input))
    (.elsif (.present (.word "if") .input) (.value (.conditional .input))
      (.elsif (.present (.word "for") .input) (.value (.loop .input)) (.value (.basic .input))))

theorem dispatch_render : dispatch.render = statementRender := by
  simp only [dispatch, ModelExpr.render.eq_def, ModelExpr.renderElse.eq_def, statementRender, Test.render, ScanExpr.render, List.append_assoc]
  rfl

def command (calls : Calls) (s : Frame) : Command → Option ApplicationScan × Frame
  | .nothing => (none, s)
  | .assign e => (none, {s with result := value calls s e})
  | .condition =>
    let (cond, effect) := calls.condition s.scope s.result.scan.position s.result.scan.facts
    (none, {s with cond, result := s.result.withReadEffect (ScalarReadEffects.unionReads s.result.readEffect effect)})
  | .positionAfter => (none, {s with result := {s.result with scan := {s.result.scan with position := s.cond.after}}})
  | .facts f => (none, {s with result := withFacts s.result (facts s f)})
  | .saveYes => (none, {s with yes := s.result.scan.facts})
  | .joinYes => (none, {s with result := withFacts s.result (s.result.scan.facts.join s.yes)})
  | .ret e => (some (value calls s e), s)
  | .sequence first second =>
    let (returned, next) := command calls s first
    match returned with
    | some result => (some result, next)
    | none => command calls next second
  | .choose t yes no => if test calls s t then command calls s yes else command calls s no

def execute (calls : Calls) (s : Frame) (fn : Function) : ApplicationScan :=
  (command calls {s with result := value calls s fn.initial} fn.body).1.getD (Basic.invalid s.before)

mutual
  def render : Command → List String
    | .condition => SourceBridge.expectedTokens
        "Read_Condition_Into (Text, Context, Result.Position, Result.Facts, Condition, Catalog => Catalog); Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Condition.Reads);"
    | .sequence first second => render first ++ render second
    | .choose t yes no => ["if"] ++ t.render ++ ["then"] ++ render yes ++ renderElse no ++ ["end", "if", ";"]
    | c => c.render
  def renderElse : Command → List String
    | .nothing => []
    | .choose t yes no => ["elsif"] ++ t.render ++ ["then"] ++ render yes ++ renderElse no
    | c => ["else"] ++ render c
end

def functionTokens (fn : Function) (name : String) : List String :=
  ["result", ":"] ++ (if fn.constant then ["constant"] else []) ++
    ["body_scan", "(", "scan", ".", "count", ")", ":="] ++ fn.initial.render ++ [";"] ++
    fn.locals.flatMap Local.render ++ ["begin"] ++ render fn.body ++ ["end", name, ";"]

theorem dispatch_eq (calls : Calls) (s : Frame) :
    model calls s dispatch =
      if s.before.scan.position = 0 then Basic.invalid s.before
      else if fixedAfter s.scope.text s.before.scan.position "if" true ≠ 0 then calls.conditional s.scope s.before
      else if fixedAfter s.scope.text s.before.scan.position "for" true ≠ 0 then calls.loopBody s.scope s.before
      else calls.basic s.scope s.before := by
  by_cases zero : s.before.scan.position = 0
  all_goals by_cases cond : fixedAfter s.scope.text s.before.scan.position "if" true ≠ 0
  all_goals by_cases loopFound : fixedAfter s.scope.text s.before.scan.position "for" true ≠ 0
  all_goals simp +instances [dispatch, model, value, test, tokenAfter, ShellToken.word, zero, cond, loopFound]

theorem tail_eq (calls : Calls) (s : Frame) :
    model calls s tailModelBody =
      if s.before.scan.position = 0 then Basic.invalid s.before
      else if atBodyStop s.scope.text s.before.scan.position s.stop then s.before
      else let next := calls.statement s.scope s.before
           if next.scan.position ≤ s.before.scan.position then Basic.invalid next
           else calls.tailModel s.scope next s.stop := by
  by_cases zero : s.before.scan.position = 0
  all_goals by_cases stopped : atBodyStop s.scope.text s.before.scan.position s.stop = true
  all_goals by_cases stalled : (calls.statement s.scope s.before).scan.position ≤ s.before.scan.position
  all_goals simp +instances [tailModelBody, model, test, value, stopAt, zero, stopped, stalled]

theorem read_eq (calls : Calls) (s : Frame) :
    execute calls s readFunction =
      let next := calls.statement s.scope s.before
      if next.scan.position = 0 then Basic.invalid next else calls.tail s.scope next s.stop := by
  by_cases missing : (calls.statement s.scope s.before).scan.position = 0 <;>
    simp +instances [execute, readFunction, Command.list, BodyNative.guard, command, value, test, stopAt,
      missing]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
