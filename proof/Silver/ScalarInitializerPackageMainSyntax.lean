module

public import Silver.ScalarInitializerPackageMainFooter
public import Silver.ComposeBooleanDeclarationSource
public import Silver.ScalarCallSummaryExecution

@[expose] public section

namespace Silver.ApplicationPackageMain.Native.SourceChecks
open SourceBridge

def mainHeader : List String := expectedTokens
  "(Sources : Units.Bundle; Exports : Parser_State; Info : Packages.Metadata) return Analysis_Result with Global => null, Pre => Units.Valid (Sources) and then Valid_State (Sources.Pool (1 .. Sources.Used), Exports) and then Packages.Complete_Metadata (Sources.Pool (1 .. Sources.Used), Info)"

end Silver.ApplicationPackageMain.Native.SourceChecks

namespace Silver.ScalarFunctions.Initializers.PackageMain
open Compose Predicate ApplicationPackages ApplicationNative ApplicationPackageMain.Native
open Occurrence

structure Calls where
  helpers : ApplicationPackageMain.Calls
  readDeclarations : Source → ParserState → Bool → PackageBindings.Metadata → ParserState
  applicationTail : Source → ParseContext → ApplicationScan → BodyStop → Bool →
    Visibility.Catalog → ProcedureBindings.Metadata → ApplicationScan

/-- Typed applications used by the two enclosing Main calls. The scalar
catalogue has the type returned by the original Main_Catalog constructor. -/
inductive Call : Type → Type 1 where
  | value {ty : Ty} (term : Expr Fn ty) : Call ty.meaning
  | readDeclarations : Call (Source → ParserState → Bool → PackageBindings.Metadata → ParserState)
  | mainCatalog : Call (ParserState → PackageBindings.Metadata → Visibility.Catalog)
  | applicationTail : Call (Source → ParseContext → ApplicationScan → BodyStop → Bool →
      Visibility.Catalog → ProcedureBindings.Metadata → ApplicationScan)
  | app {a b : Type} (fn : Call (a → b)) (argument : Call a) : Call b

def Call.eval (calls : Calls) (locals : Locals) : Call a → a
  | .value term => term.eval (modelFunctions calls.helpers) locals
  | .readDeclarations => calls.readDeclarations
  | .mainCatalog => Occurrence.mainCatalog
  | .applicationTail => calls.applicationTail
  | .app f a => f.eval calls locals (a.eval calls locals)

def Call.render : Call a → List String
  | .value term => term.render functionNames
  | .readDeclarations => ["read_declarations"]
  | .mainCatalog => ["main_catalog"]
  | .applicationTail => ["application_tail"]
  | .app f a =>
    match f with
    | .app _ _ => f.render.dropLast ++ [","] ++ a.render ++ [")"]
    | _ => f.render ++ ["("] ++ a.render ++ [")"]

def Call.scoped (scope : ApplicationNative.Scope) : Call a → Bool
  | .value term => term.wellFormedRoot functionNames && term.scoped scope
  | .readDeclarations | .mainCatalog | .applicationTail => true
  | .app f a => f.scoped scope && a.scoped scope

def read : Call ParserState :=
  Call.readDeclarations |>.app (.value sourceText) |>.app (.value frame) |>.app (.value boundArguments) |>.app (.value info)

def tail : Call ApplicationScan :=
  let catalog := Call.mainCatalog |>.app (.value frame) |>.app (.value info)
  Call.applicationTail |>.app (.value sourceText) |>.app (.value (.variable (ty := .parseContext) "context")) |>.app (.value input)
    |>.app (.value (.bodyStop .endOnly)) |>.app (.value (.truth true)) |>.app catalog |>.app (.value (.field .stateProcedures frame))

def startHeader : Command := .list [
  .choose importedRejected (.returned .invalidAnalysis) .nothing,
  .assign (.field .nameFirst (.variable "declaration"))
    (.app (.app (.function .skipAt) sourceText) (take (.field .contextAfter contextClausesValue) (.word "procedure"))),
  .assign (.field .nameAfter (.variable "declaration"))
    (take (.field .nameFirst (.variable "declaration")) (.word "main")),
  .assign (.variable "start") (.app (.app (.function .sparkPragmaAfter) sourceText)
    (take (.field .nameAfter (.variable "declaration")) (.word "is"))),
  .choose (.eq (.variable "start") (.number 0)) (.returned .invalidAnalysis) .nothing,
  .assign (.variable "frame") (.app (.app (.app (.app (.function .importedFrame) sourceText) exports) info) (.variable "start"))]

def optionalArgument : Command := .list [
  .choose argumentsWith (.block [⟨.parserState, ["bound"], true, some (.app (.app (.function .argumentAt) sourceText) frame), []⟩]
    (.choose (.ne (.field .statePosition (.variable "bound")) (.number 0))
      (.assign (.variable "frame") (.variable (ty := .state) "bound")) .nothing)) .nothing,
  .choose (.eq (.field .statePosition frame) (.number 0)) (.returned .invalidAnalysis) .nothing]

def header := Command.sequence startHeader optionalArgument

def beginToken : Command := .list [
  .assign (.field .statePosition (.variable "frame")) (take (.field .statePosition frame) (.word "begin")),
  .choose (.eq (.field .statePosition frame) (.number 0)) (.returned .invalidAnalysis) .nothing]

def bodyInputs : List Declaration := bodyDeclarations.take 2

def render : List String :=
  mainDeclarations.flatMap Declaration.render ++ ["begin"] ++ header.render ++ ["frame", ":="] ++ read.render ++ [";"] ++
  beginToken.render ++ ["declare"] ++ bodyInputs.flatMap Declaration.render ++
  bodyAssertions.flatMap (fun test => (ApplicationPackageBodies.Statements.Command.staticAssert test).render assertionNames) ++
  ["result", ":", "constant", "application_scan", ":="] ++ tail.render ++ [";"] ++ footer.renderOwner ++
    ["begin"] ++ footer.render ++ ["end", ";", "end", "package_main_at", ";"]

def runBody (calls : Calls) (locals : Locals) : ApplicationAdmission.AnalysisResult :=
  let primitives := modelFunctions calls.helpers
  let inside := bodyInputs.foldl (ApplicationPackageMain.Native.Declaration.eval primitives) locals
  footer.eval calls.helpers (inside.set .appScan "result" (tail.eval calls inside))

def runRead (calls : Calls) (locals : Locals) : ApplicationAdmission.AnalysisResult :=
  let declared := locals.set .state "frame" (read.eval calls locals)
  beginToken.eval (modelFunctions calls.helpers) declared (runBody calls)

def eval (calls : Calls) (locals : Locals) : ApplicationAdmission.AnalysisResult :=
  let primitives := modelFunctions calls.helpers
  let initial := mainDeclarations.foldl (ApplicationPackageMain.Native.Declaration.eval primitives) locals
  header.eval primitives initial (runRead calls)

def checkedTree : Bool :=
  let outer := declarationsScope [(.bundle, "sources"), (.state, "exports"), (.metadata, "info")] [] mainDeclarations
  let inner := declarationsScope outer.2.1 outer.2.2 bodyInputs
  mainDeclarations.all Declaration.wellFormed && outer.1 && header.wellFormed && header.scoped outer.2.1 outer.2.2 &&
    decide ("frame" ∈ outer.2.2) && read.scoped outer.2.1 && beginToken.wellFormed && beginToken.scoped outer.2.1 outer.2.2 &&
    bodyInputs.all Declaration.wellFormed && inner.1 && bodyAssertions.all (fun test =>
      (ApplicationPackageBodies.Statements.Command.staticAssert test).wellFormed assertionNames false && test.scoped inner.2.1) &&
    tail.scoped inner.2.1 && footer.scoped (inner.2.1.bind .appScan "result") inner.2.2

theorem checked_tree : checkedTree = true := by decide +kernel

structure Checked (tokens : List String) : Prop where
  header : SourceBridge.functionHeader "package_main_at" "is" tokens = some SourceChecks.mainHeader
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "package_main_at" tokens = some render

end Silver.ScalarFunctions.Initializers.PackageMain
