module

public import Silver.ScalarWorkerLoopSourceTree
public import Silver.ComposeBooleanDeclarationSource
public import Silver.ScalarWorkerOrdinaryScanner

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.LoopSource
open Compose Predicate ConditionNative.Reached SourceBridge Loop.Program Initializers.MainPhysical Initializers.MainPhysical.WorkerScanner

def updates (items : List LoopNative.Update) : List String := items.flatMap LoopNative.Update.render

def arrayPath : LoopNative.Command := .list [
  LoopNative.guard .pure, .update .iterable, .choose .reverse (.update .reverse) .nothing,
  .arrayScope (.list [LoopNative.guard .invalidArray, .update .arrayOpening, .update .arrayBounds]),
  .update .arrayDefinite]

def rangeOpened := expectedTokens
  "declare Shape : constant Scalar_Expressions.Expression_Result := Scalar_Expressions.Read_Array_Attribute (Text, Result.Position, Context.Scalar_Names, Context.Array_Names, First, After, Range_Query => True); begin"

def boundCall (destination : String) : List String :=
  [destination, ":="] ++ expectedTokens "Read_Counted_Bound (Text, Context, Result.Position, Scan.Facts, First, After, Catalog => Catalog);"

def renderHeader : Loop.Program.Header → List String
  | .binder next => (LoopNative.guard .invalidName).render ++ renderHeader next
  | .iterable other =>
    ["if"] ++ LoopNative.Test.array.render ++ ["then"] ++ arrayPath.render ++ ["else"] ++
    LoopNative.Update.inside.render ++ (LoopNative.Command.choose .reverse (.update .reverse) .nothing).render ++
    rangeOpened ++ renderHeader other ++ ["end", ";", "end", "if", ";"]
  | .range other => ["if"] ++ LoopNative.Test.hasRange.render ++ ["then"] ++
    updates [.rangeOpening, .rangeBounds, .arrayDefinite] ++ ["else"] ++ renderHeader other ++ ["end", "if", ";"]
  | .counted reads =>
    boundCall "low" ++ LoopNative.Update.delimiter.render ++ boundCall "high" ++
    ["result", ".", "reads", ":="] ++ reads.render ["result"] ++ [";"] ++ updates [.opening, .bounds, .definite]

def declarations := expectedTokens
  "Result : Body_Scan (Scan.Count) := Body_Token (Text, Context, Scan, For_Keyword); First : constant Literal_Position := Skip_At (Text, Result.Position); After : constant Literal_Position := Name_After (Text, First); Low, High : Scalar_Expressions.Expression_Result; Index_Bounds : Scalars.Interval; Definite : Boolean; begin"

def fields : List LoopNative.ScanField := [.position, .target, .capacity, .assigned, .output]

def releasePath : LoopNative.Command :=
  .choose .empty (.update .restoreFacts) (.choose .definite (.update .bodyPath) (.update .joinFacts))

def render (tree : Loop.Program.Body) : List String :=
  declarations ++ renderHeader tree.opening ++ (LoopNative.guard .nonadvancing).render ++ LoopNative.Update.widen.render ++
  expectedTokens "declare Inner : Body_Context := Context; Inner_Scan : Body_Scan (Scan.Count + 1); begin" ++
  LoopNative.Update.inner.render ++ updates (fields.map LoopNative.Update.copyToInner) ++
  renderCopies tree.enterMasks ["result"] ["inner_scan"] ++
  updates [.innerPath, .clearInnerValues, .copyInnerValues, .indexValue] ++
  expectedTokens "Inner_Scan := Read_Body (Text, Inner, Inner_Scan," ++ [BodyNative.stopName tree.childStop] ++
  expectedTokens ", Catalog, Procedure_Catalog);" ++ (LoopNative.guard .innerNonadvancing).render ++
  updates (fields.map LoopNative.Update.copyFromInner) ++ renderCopies tree.exitMasks ["inner_scan"] ["result"] ++
  releasePath.render ++ ["end", ";"] ++ updates (tree.footer.map LoopNative.Update.token) ++
  (LoopNative.guard .nonadvancing).render ++ expectedTokens "return Result; end Loop_Body;"

structure Checked (tokens : List String) : Prop where
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "loop_body" tokens = some (render Loop.Program.body)

/-- The source tree executes with the same bound imports, inner context,
entry-flow read masks, child return and three body tokens on every exit. -/
theorem execution {file} (site : Loop.Site file) (child : Loop.ChildCalls .ordinary) :
    Loop.Program.body.execute .ordinary site
      (Counted.read file site.ctx site.catalog site.binder none site.before.scan.facts site.bodies site.lengths) child =
      Loop.statement .ordinary site child :=
  Loop.Program.execution .ordinary site child

theorem worker_execution {file} (w : PhysicalWorkers) (ctx : Predicate.Native.Context)
    (site : Loop.Site file) (child : Loop.ChildCalls .ordinary) :
    Loop.Program.body.execute .ordinary site (boundWorker w ctx site) child = loopStatement w ctx .ordinary site child :=
  Loop.Program.worker w ctx .ordinary site child

theorem worker_transition {file} (w : PhysicalWorkers) (p : OriginalBody file) (run : BodyReader)
    (scope : Scope) (before : ApplicationPackages.ApplicationScan) :
    OrdinaryScan.transition w p run .loopBody scope before =
      Loop.Program.body.execute .ordinary (p.loopSite scope before)
        (boundWorker w (p.native scope) (p.loopSite scope before)) (loopChildren run scope) :=
  (worker_execution w (p.native scope) (p.loopSite scope before) (loopChildren run scope)).symm

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.LoopSource
