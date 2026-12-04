module

public import Silver.ScalarWorkerAssignmentSource
public import Silver.ScalarWorkerOrdinaryScanner
public import Silver.ScalarControlOrdinarySource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached
open ApplicationPackages SourceBridge WorkerScanner ControlNative

/-- Parameterize only the dispatch subtree; declarations, early failure and
terminator handling retain their existing checked spelling. -/
def basicTokens (tree : Basic.Dispatch) : List String :=
  expectedTokens "Result : Body_Scan (Scan.Count) := Scan; Value : Expression_Result; Target : String_Target_Result; Character_Value : Value_Result; Head : Procedure_Head; begin" ++
  (BasicNative.guard .zeroResult).render ++ tree.render ++ (BasicNative.Update.token (.symbol ";")).render ++
  (BasicNative.guard .nonadvancing).render ++ BasicNative.Command.returnResult.render ++ expectedTokens "end Basic_Body;"

def basicExecute {file} (w : PhysicalWorkers) (s : BasicStatement.Site file) (tree : Basic.Dispatch) : ApplicationScan :=
  if s.before.scan.position = 0 then Basic.invalid s.before else
    let selected := tree.select (BasicNative.Test.eval BasicNative.modelPrimitives
      {text := file.prefixBytes, context := s.ctx, scan := s.before.scan})
    let arm : Basic.Outcome := match selected with
      | .scalarAssignment => .ordinary ((Assignments.Native.implementation .integer).execute
          (scalar w file.prefixBytes s.ctx) s.ctx.model s.catalog s.before)
      | .booleanAssignment => .ordinary ((Assignments.Native.implementation .boolean).execute
          (scalar w file.prefixBytes s.ctx) s.ctx.model s.catalog s.before)
      | remaining => basicArms w s remaining
    match arm with
    | .ordinary scan => Basic.finish file.prefixBytes s.before scan
    | .returned scan => scan

structure BasicInterpretation (tokens : List String) (w : PhysicalWorkers) : Prop where
  source : Basic.Checked tokens
  dispatch :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "basic_body" tokens =
      some (basicTokens Basic.dispatch) ∧
    ∀ {file} (s : BasicStatement.Site file), basicRead w s = basicExecute w s Basic.dispatch

theorem basic_interpreted {tokens} (source : Basic.Checked tokens) (w : PhysicalWorkers) :
    BasicInterpretation tokens w where
  source := source
  dispatch := ⟨source.basic_body, fun _ => rfl⟩

/-- Direct source-tree denotations for the ordinary scanner. Loop_Body is
checked by its separate complete loop witness. The Body_Tail wrapper uses its
native-proved Static contract on reached legal invocations; it is not asserted
to equal the mathematical parser on arbitrary Ada executions. -/
structure OrdinaryInterpretation (tokens : List String) (w : PhysicalWorkers) : Prop where
  source : Ordinary.Checked tokens
  statement :
    Silver.Source.expressionBody "statement_body" tokens = some Ordinary.dispatch.render ∧
    ∀ {file} (p : Ordinary.OriginalBody file) run scope before,
      OrdinaryScan.transition w p run .statement scope before =
        Ordinary.model (OrdinaryScan.recursive w p run) {scope, before} Ordinary.dispatch
  conditional :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "conditional_body" tokens =
      some (Ordinary.functionTokens BodyNative.conditionalFunction "conditional_body") ∧
    ∀ {file} (p : Ordinary.OriginalBody file) run scope before,
      OrdinaryScan.transition w p run .conditional scope before =
        Ordinary.execute (OrdinaryScan.recursive w p run) {scope, before} BodyNative.conditionalFunction
  alternative :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "alternative_body" tokens =
      some (Ordinary.functionTokens BodyNative.alternativeFunction "alternative_body") ∧
    ∀ {file} (p : Ordinary.OriginalBody file) run scope before,
      OrdinaryScan.transition w p run .alternative scope before =
        Ordinary.execute (OrdinaryScan.recursive w p run) {scope, before} BodyNative.alternativeFunction
  tailModel :
    Silver.Source.expressionBody "body_tail_model" tokens = some BodyNative.tailModelBody.render ∧
    ∀ {file} (p : Ordinary.OriginalBody file) run scope before stop,
      OrdinaryScan.transition w p run (.tailModel stop) scope before =
        Ordinary.model (OrdinaryScan.recursive w p run) {scope, before, stop} BodyNative.tailModelBody
  tailDispatch :
    functionHeader "body_tail" ";" tokens = some Ordinary.tailSpec ∧
    ∀ {file} (p : Ordinary.OriginalBody file) run scope before stop,
      Ordinary.PhysicalEntry w p scope before →
      OrdinaryScan.transition w p run (.tail stop) scope before = run (.tailModel stop) scope before
  read :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_body" tokens =
      some (Ordinary.functionTokens BodyNative.readFunction "read_body") ∧
    ∀ {file} (p : Ordinary.OriginalBody file) run scope before stop,
      OrdinaryScan.transition w p run (.read stop) scope before =
        Ordinary.execute (OrdinaryScan.recursive w p run) {scope, before, stop} BodyNative.readFunction
  recursiveCalls : ∀ {file} (p : Ordinary.OriginalBody file) site,
    OrdinaryScan.read w p site =
      OrdinaryScan.transition w p (Ordinary.below file site (OrdinaryScan.read w p))
        site.routine site.scope site.before

theorem ordinary_interpreted {tokens} (source : Ordinary.Checked tokens) (w : PhysicalWorkers) :
    OrdinaryInterpretation tokens w where
  source := source
  statement := ⟨source.statementBody, fun _ _ _ _ => rfl⟩
  conditional := ⟨source.conditional, fun _ _ _ _ => rfl⟩
  alternative := ⟨source.alternative, fun _ _ _ _ => rfl⟩
  tailModel := ⟨source.modelBody, fun _ _ _ _ _ => rfl⟩
  tailDispatch := ⟨source.tailContract, fun _ _ _ _ _ _ => rfl⟩
  read := ⟨source.readBody, fun _ _ _ _ _ => rfl⟩
  recursiveCalls := fun p site => OrdinaryScan.read_eq w p site

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
